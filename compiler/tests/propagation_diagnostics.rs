use cavo_compiler::{
    Compilation,
    diagnostic::{Applicability, Diagnostic},
    syntax::ast::{ExprKind, UnaryOp},
};

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("propagation.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check_mir();
    compilation
}

fn only_error<'a>(compilation: &'a Compilation, code: &str) -> &'a Diagnostic {
    let [error] = compilation.diagnostics.as_slice() else {
        panic!("{:#?}", compilation.diagnostics);
    };
    assert_eq!(error.code, code, "{error:?}");
    error
}

fn advice(compilation: &Compilation, error: &Diagnostic, original: &str, replacement: &str) {
    let [suggestion] = error.suggestions.as_slice() else {
        panic!("{error:?}");
    };
    assert_eq!(suggestion.applicability, Applicability::Advice);
    assert_eq!(
        compilation
            .sources
            .file(suggestion.span.file)
            .slice(suggestion.span),
        original
    );
    assert_eq!(suggestion.replacement(&compilation.sources), replacement);
    assert!(error.render(&compilation.sources).contains(replacement));
}

#[test]
fn postfix_on_a_moved_named_result_explains_the_actual_consumption() {
    let source = "struct Item { i32 value; } \
        Result<Item, i32> f(Result<Item, i32> result) { return Result::Ok(move result?); }";
    let c = check(source);
    let error = only_error(&c, "E-MOVE-EXPLICIT");
    assert_eq!(
        c.sources.file(error.primary.file).slice(error.primary),
        "result"
    );
    assert_eq!(
        error.primary_label.as_deref(),
        Some("`?` consumes this non-Copy Result")
    );
    assert!(
        error
            .notes
            .iter()
            .any(|note| note.contains("move (result?)"))
    );
    advice(&c, error, "move result?", "(move result)?");
    let accepted = check(&source.replace("move result?", "(move result)?"));
    assert!(
        accepted.diagnostics.is_empty(),
        "{:#?}",
        accepted.diagnostics
    );
}

#[test]
fn copy_results_and_temporaries_need_no_grouping_advice() {
    let c = check(
        "struct Item { i32 value; } \
         Result<Item, i32> make() { return Result::Ok(Item { value: 1 }); } \
         Result<Item, i32> temporary() { return Result::Ok(move make()?); } \
         Result<i32, i32> copied(Result<i32, i32> result) { return Result::Ok(move result?); }",
    );
    assert!(c.diagnostics.is_empty(), "{:#?}", c.diagnostics);
}

#[test]
fn grouping_the_try_inside_spawn_marks_the_inner_question() {
    let c = check("i32 f() { scope { (spawn (work(42)?)); } return 0; }");
    let error = only_error(&c, "E-PARSE-SPAWN");
    assert_eq!(c.sources.file(error.primary.file).slice(error.primary), "?");
    advice(&c, error, "spawn (work(42)?)", "(spawn work(42))?");
}

const WORK: &str = "import std::task; void work() {} struct Failure {}";
const FROM_ADMISSION: &str = "
    impl<F> From<task::SpawnError<F>> for Failure {
        @effects(write_memory, free_memory, ffi)
        Failure from(task::SpawnError<F> value) { return Failure {}; }
    }
";

#[test]
fn a_second_question_after_spawn_gets_join_advice() {
    let source = format!(
        "{WORK} {FROM_ADMISSION} Result<void, Failure> f() {{ \
            scope {{ auto t = spawn work()??; }} return Result::Ok(()); }}"
    );
    let c = check(&source);
    let error = only_error(&c, "E-TRY-RESULT");
    assert_eq!(error.primary.start as usize, source.find("??").unwrap() + 1);
    assert!(
        error
            .notes
            .iter()
            .any(|note| note.contains("Task<'_, void>"))
    );
    advice(&c, error, "?", ".join()?");
}

#[test]
fn a_failed_admission_conversion_does_not_cascade_into_the_second_question() {
    let source = format!(
        "{WORK} Result<void, Failure> f() {{ \
            scope {{ auto t = spawn work()??; }} return Result::Ok(()); }}"
    );
    let c = check(&source);
    let error = only_error(&c, "E-TRY-FROM");
    assert_eq!(error.primary.start as usize, source.find("??").unwrap());
    let label = error.primary_label.as_deref().unwrap();
    assert!(
        label.contains("`task::SpawnError<Capture>` to `Failure`"),
        "{error:?}"
    );
    assert!(
        error
            .labels
            .iter()
            .any(|label| label.message.contains("this function propagates"))
    );
    assert!(
        error
            .helps
            .iter()
            .any(|help| help.contains("From<task::SpawnError<F>>"))
    );
}

#[test]
fn conversion_errors_identify_the_nearest_try_block() {
    let c = check(
        "struct Target {} Result<i32, i32> input() { return Result::Err(1); } \
         Result<i32, i32> f() { Result<i32, Target> result = try { input()? }; return Result::Ok(0); }",
    );
    let error = only_error(&c, "E-TRY-FROM");
    assert_eq!(c.sources.file(error.primary.file).slice(error.primary), "?");
    assert_eq!(error.labels.len(), 1);
    let boundary = &error.labels[0];
    assert_eq!(
        c.sources.file(boundary.span.file).slice(boundary.span),
        "try"
    );
    assert!(boundary.message.contains("`Target`"));
}

#[test]
fn spawn_arguments_admission_and_join_have_distinct_postfix_nodes() {
    let source = "i32 f() { scope { auto result = spawn work(input()?)?.join()?; } return 0; }";
    let mut c = Compilation::default();
    let file = c.sources.add("grouping.cavo", source.into()).unwrap();
    c.parse(file);
    assert!(c.diagnostics.is_empty(), "{:#?}", c.diagnostics);
    let mut sites: Vec<_> = c
        .ast
        .expressions
        .iter()
        .filter_map(|expr| {
            let ExprKind::Try {
                value,
                question: Some(question),
            } = expr.kind
            else {
                return None;
            };
            let operand = c.ast.expr(value);
            Some((
                question,
                c.sources.file(file).slice(operand.span),
                &operand.kind,
            ))
        })
        .collect();
    sites.sort_by_key(|(question, _, _)| question.start);
    let [
        (_, "input()", ExprKind::Call { .. }),
        (
            _,
            "spawn work(input()?)",
            ExprKind::Unary {
                op: UnaryOp::Spawn, ..
            },
        ),
        (_, "spawn work(input()?)?.join()", ExprKind::Call { .. }),
    ] = sites.as_slice()
    else {
        panic!("{sites:#?}");
    };
}
