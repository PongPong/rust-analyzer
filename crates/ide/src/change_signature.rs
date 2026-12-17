//! Changes function parameter declarations and their call sites.

use hir::Semantics;
use ide_db::{
    FxHashMap, FxHashSet, RootDatabase, defs::Definition, search::ReferenceCategory,
    text_edit::TextEdit,
};
use syntax::{
    AstNode, Edition, SourceFile, SyntaxKind, TextRange,
    algo::{find_node_at_offset, find_node_at_range},
    ast::{self, HasArgList, HasAttrs, HasName, HasVisibility},
};

use crate::{FileId, FilePosition, SourceChange};

/// A parameter in the requested signature, in its new position.
#[derive(Debug, Clone)]
pub enum ChangeSignatureParameter {
    Existing(usize),
    New(NewSignatureParameter),
}

/// A new parameter and the literal argument to insert at every call.
#[derive(Debug, Clone)]
pub struct NewSignatureParameter {
    pub declaration: String,
    pub argument: String,
}

pub(crate) fn prepare_change_signature(
    db: &RootDatabase,
    position: FilePosition,
) -> Result<Vec<String>, String> {
    let sema = Semantics::new(db);
    let function = find_function(&sema, position)?;
    let params = function.param_list().ok_or("Missing parameter list")?;
    Ok(params.params().map(|param| param.syntax().text().to_string()).collect())
}

fn find_function(
    sema: &Semantics<'_, RootDatabase>,
    position: FilePosition,
) -> Result<ast::Fn, String> {
    let file_id =
        sema.attach_first_edition_opt(position.file_id).ok_or("File is not part of a crate")?;
    let source = sema.parse(file_id);
    let function: ast::Fn =
        find_node_at_offset(source.syntax(), position.offset).ok_or("Expected a function")?;
    if !function
        .name()
        .is_some_and(|name| name.syntax().text_range().contains_inclusive(position.offset))
    {
        return Err("Select the function name".to_owned());
    }
    if function.visibility().is_some()
        || function.abi().is_some()
        || function.body().is_none()
        || function.attrs().next().is_some()
        || function
            .syntax()
            .ancestors()
            .skip(1)
            .any(|node| ast::Impl::can_cast(node.kind()) || ast::Trait::can_cast(node.kind()))
    {
        return Err("Only private free functions without attributes are supported".to_owned());
    }
    Ok(function)
}

pub(crate) fn change_signature(
    db: &RootDatabase,
    position: FilePosition,
    parameters: &[ChangeSignatureParameter],
) -> Result<SourceChange, String> {
    let sema = Semantics::new(db);
    let file_id =
        sema.attach_first_edition_opt(position.file_id).ok_or("File is not part of a crate")?;
    let function = find_function(&sema, position)?;
    let function_def = sema.to_def(&function).ok_or("Function could not be resolved")?;
    let params = function.param_list().ok_or("Missing parameter list")?;
    if params.self_param().is_some()
        || params.l_paren_token().is_none()
        || params.r_paren_token().is_none()
        || has_comments(params.syntax())
    {
        return Err("Unsupported parameter list".to_owned());
    }
    let old_params = params.params().collect::<Vec<_>>();
    let mut names = FxHashSet::default();
    let mut bindings = Vec::new();
    for param in &old_params {
        let Some(ast::Pat::IdentPat(binding)) = param.pat() else {
            return Err("Only identifier parameters are supported".to_owned());
        };
        let name = binding.name().ok_or("Missing parameter name")?.text().to_owned();
        if binding.pat().is_some()
            || param.attrs().next().is_some()
            || param.ty().is_none()
            || !names.insert(normalize_name(&name).to_owned())
        {
            return Err("Unsupported parameter".to_owned());
        }
        bindings.push(binding);
    }

    let mut seen = FxHashSet::default();
    let mut new_declarations = Vec::new();
    let edition = file_id.edition(db);
    for param in parameters {
        match param {
            ChangeSignatureParameter::Existing(index) => {
                let old = old_params.get(*index).ok_or("Parameter index is out of range")?;
                if !seen.insert(*index) {
                    return Err("A parameter cannot occur twice".to_owned());
                }
                new_declarations.push(old.syntax().text().to_string());
            }
            ChangeSignatureParameter::New(new) => {
                let name = validate_new_parameter(&new.declaration, edition)?;
                if !names.insert(normalize_name(&name).to_owned())
                    || function
                        .syntax()
                        .descendants()
                        .filter_map(ast::NameRef::cast)
                        .any(|reference| normalize_name(reference.text()) == normalize_name(&name))
                {
                    return Err("New parameter may shadow an existing name".to_owned());
                }
                validate_literal(&new.argument, edition)?;
                new_declarations.push(new.declaration.trim().to_owned());
            }
        }
    }
    for (index, binding) in bindings.iter().enumerate() {
        if !seen.contains(&index) {
            let local = sema.to_def(binding).ok_or("Parameter could not be resolved")?;
            if Definition::Local(local).usages(&sema).at_least_one() {
                return Err("Cannot remove a parameter that is used".to_owned());
            }
        }
    }

    let mut edits = FxHashMap::<FileId, Vec<(TextRange, String)>>::default();
    edits
        .entry(position.file_id)
        .or_default()
        .push((params.syntax().text_range(), format!("({})", new_declarations.join(", "))));

    for (ref_file, references) in Definition::Function(function_def).usages(&sema).all() {
        let source = sema.parse(ref_file);
        for reference in references {
            if reference.category.contains(ReferenceCategory::IMPORT)
                || sema
                    .hir_file_for(
                        reference.name.syntax().parent().as_ref().ok_or("Unsupported reference")?,
                    )
                    .is_macro()
            {
                return Err("Imports and macro references are not supported".to_owned());
            }
            let call: ast::CallExpr = find_node_at_range(source.syntax(), reference.range)
                .ok_or("Function is used somewhere other than a direct call")?;
            if !call
                .expr()
                .is_some_and(|callee| callee.syntax().text_range().contains_range(reference.range))
            {
                return Err("Function is used somewhere other than a direct call".to_owned());
            }
            let args = call.arg_list().ok_or("Call has no argument list")?;
            if args.l_paren_token().is_none()
                || args.r_paren_token().is_none()
                || has_comments(args.syntax())
            {
                return Err("Incomplete or commented argument lists are not supported".to_owned());
            }
            let old_args = args.args().collect::<Vec<_>>();
            if old_args.len() != old_params.len() {
                return Err("Call argument count does not match the declaration".to_owned());
            }
            let effectful_args = old_args
                .iter()
                .enumerate()
                .filter_map(|(index, arg)| (!matches!(arg, ast::Expr::Literal(_))).then_some(index))
                .collect::<Vec<_>>();
            let retained_effectful_args = parameters
                .iter()
                .filter_map(|param| match param {
                    ChangeSignatureParameter::Existing(index) if effectful_args.contains(index) => {
                        Some(*index)
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            if effectful_args != retained_effectful_args {
                return Err("Cannot remove or reorder non-literal arguments".to_owned());
            }
            let new_args = parameters
                .iter()
                .map(|param| match param {
                    ChangeSignatureParameter::Existing(index) => {
                        old_args[*index].syntax().text().to_string()
                    }
                    ChangeSignatureParameter::New(new) => new.argument.trim().to_owned(),
                })
                .collect::<Vec<_>>();
            edits
                .entry(ref_file.file_id(db))
                .or_default()
                .push((args.syntax().text_range(), format!("({})", new_args.join(", "))));
        }
    }

    let mut result = SourceChange::default();
    for (file_id, mut file_edits) in edits {
        file_edits.sort_by_key(|(range, _)| range.start());
        if file_edits.windows(2).any(|pair| pair[0].0.end() > pair[1].0.start()) {
            return Err("Overlapping edits are not supported".to_owned());
        }
        let mut builder = TextEdit::builder();
        for (range, text) in file_edits {
            builder.replace(range, text);
        }
        result.insert_source_edit(file_id, builder.finish());
    }
    Ok(result)
}

fn has_comments(node: &syntax::SyntaxNode) -> bool {
    node.descendants_with_tokens().any(|it| {
        matches!(
            it.kind(),
            SyntaxKind::COMMENT | SyntaxKind::OUTER_DOC_COMMENT | SyntaxKind::INNER_DOC_COMMENT
        )
    })
}

fn normalize_name(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

fn validate_new_parameter(declaration: &str, edition: Edition) -> Result<String, String> {
    let parsed = SourceFile::parse(&format!("fn f({declaration}) {{}}"), edition);
    if !parsed.errors().is_empty() {
        return Err("Invalid parameter declaration".to_owned());
    }
    let function = parsed
        .tree()
        .syntax()
        .descendants()
        .find_map(ast::Fn::cast)
        .ok_or("Invalid parameter declaration")?;
    let list = function.param_list().ok_or("Invalid parameter declaration")?;
    let mut params = list.params();
    let param = params.next().ok_or("Invalid parameter declaration")?;
    if params.next().is_some()
        || list.self_param().is_some()
        || param.syntax().text() != declaration.trim()
        || param.ty().is_none()
        || param.attrs().next().is_some()
    {
        return Err("Expected one typed parameter".to_owned());
    }
    let Some(ast::Pat::IdentPat(binding)) = param.pat() else {
        return Err("Only identifier parameters are supported".to_owned());
    };
    if binding.pat().is_some() {
        return Err("Only identifier parameters are supported".to_owned());
    }
    Ok(binding.name().ok_or("Missing parameter name")?.text().to_owned())
}

fn validate_literal(argument: &str, edition: Edition) -> Result<(), String> {
    let parsed = ast::Expr::parse(argument.trim(), edition);
    if !parsed.errors().is_empty()
        || !matches!(ast::Expr::cast(parsed.syntax_node()), Some(ast::Expr::Literal(_)))
    {
        return Err("Only literal new arguments are supported".to_owned());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::{ChangeSignatureParameter as Parameter, NewSignatureParameter, fixture};

    fn new(declaration: &str, argument: &str) -> Parameter {
        Parameter::New(NewSignatureParameter {
            declaration: declaration.to_owned(),
            argument: argument.to_owned(),
        })
    }

    #[test]
    fn add_remove_and_reorder() {
        let (analysis, position) = fixture::position(
            r#"
fn f$0(a: i32, unused: i32, b: i32) -> i32 { a + b }
fn main() { f(1, 2, 3); }
"#,
        );
        let change = analysis
            .change_signature(
                position,
                &[Parameter::Existing(2), new("c: i32", "4"), Parameter::Existing(0)],
            )
            .unwrap()
            .unwrap();
        let (edit, _) = change.source_file_edits.get(&position.file_id).unwrap();
        let mut text = analysis.file_text(position.file_id).unwrap().to_string();
        edit.apply(&mut text);
        assert_eq!(
            text,
            "fn f(b: i32, c: i32, a: i32) -> i32 { a + b }\nfn main() { f(3, 4, 1); }\n"
        );
    }

    #[test]
    fn rejects_removing_used_parameter() {
        let (analysis, position) = fixture::position("fn f$0(a: i32) { a; }");
        assert!(analysis.change_signature(position, &[]).unwrap().is_err());
    }

    #[test]
    fn rejects_side_effecting_reordered_arguments() {
        let (analysis, position) =
            fixture::position("fn f$0(a: i32, b: i32) {} fn g() { f(x(), y()); }");
        assert!(
            analysis
                .change_signature(position, &[Parameter::Existing(1), Parameter::Existing(0)])
                .unwrap()
                .is_err()
        );
    }

    #[test]
    fn preserves_non_literal_argument_order() {
        let (analysis, position) =
            fixture::position("fn f$0(a: i32, b: i32) {} fn g() { f(x(), 2); }");
        let change = analysis
            .change_signature(
                position,
                &[Parameter::Existing(1), new("c: i32", "3"), Parameter::Existing(0)],
            )
            .unwrap()
            .unwrap();
        let (edit, _) = change.source_file_edits.get(&position.file_id).unwrap();
        let mut text = analysis.file_text(position.file_id).unwrap().to_string();
        edit.apply(&mut text);
        assert_eq!(text, "fn f(b: i32, c: i32, a: i32) {} fn g() { f(2, 3, x()); }");
    }

    #[test]
    fn rejects_invalid_changes_and_function_values() {
        let (analysis, position) = fixture::position("fn f$0(a: i32) {} fn g() { let _f = f; }");
        for parameters in [
            vec![Parameter::Existing(0), Parameter::Existing(0)],
            vec![Parameter::Existing(2)],
            vec![new("x: i32, y: i32", "1")],
            vec![new("x: i32", "g()")],
            vec![Parameter::Existing(0)],
        ] {
            assert!(analysis.change_signature(position, &parameters).unwrap().is_err());
        }
    }

    #[test]
    fn edits_calls_in_other_files() {
        let (analysis, position) = fixture::position(
            r#"
//- /main.rs
mod child;
fn f$0(a: i32) {}
//- /child.rs
fn g() { super::f(1); }
"#,
        );
        let change = analysis
            .change_signature(position, &[Parameter::Existing(0), new("b: i32", "2")])
            .unwrap()
            .unwrap();
        let mut results = change
            .source_file_edits
            .into_iter()
            .map(|(file_id, (edit, _))| {
                let mut text = analysis.file_text(file_id).unwrap().to_string();
                edit.apply(&mut text);
                text
            })
            .collect::<Vec<_>>();
        results.sort();
        assert_eq!(
            results,
            ["fn g() { super::f(1, 2); }\n", "mod child;\nfn f(a: i32, b: i32) {}\n"]
        );
    }

    #[test]
    fn rejects_imports_and_non_name_positions() {
        let (analysis, position) = fixture::position(
            "fn f$0(a: i32) {} mod m { use super::f as alias; fn g() { alias(1); } }",
        );
        assert!(
            analysis
                .change_signature(position, &[Parameter::Existing(0), new("b: i32", "2")])
                .unwrap()
                .is_err()
        );

        let (analysis, position) = fixture::position("fn f(a: i32) { $0a; }");
        assert!(analysis.prepare_change_signature(position).unwrap().is_err());
    }

    #[test]
    fn rejects_raw_identifier_collisions() {
        let (analysis, position) = fixture::position("fn f$0(foo: i32) {}");
        assert!(
            analysis
                .change_signature(position, &[Parameter::Existing(0), new("r#foo: i32", "1")])
                .unwrap()
                .is_err()
        );
    }
}
