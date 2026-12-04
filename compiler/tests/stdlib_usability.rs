use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("usability.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check_monomorphized();
    compilation
}

fn accepted(source: &str) {
    let compilation = check(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{source}\n{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn declared_slice_return_retains_mutable_permission() {
    accepted(
        "i32 main() { i32[1] data = [0]; match (move slice::get_mut(&mut data, 0)) { Option::Some(value) => { *value = 50; }, Option::None => {} }; return data[0]; }",
    );
    accepted(
        "@effects(write_memory) Option<&'a mut i32> select<'a>(&'a mut [i32] data) { return some(&mut data[0]); } i32 main() { i32[1] data = [0]; match (move select(&mut data)) { Option::Some(value) => { *value = 50; }, Option::None => {} }; return data[0]; }",
    );
}

#[test]
fn temporary_match_subjects_consume_once_without_move_spelling() {
    accepted(
        "i32 main() { i32[1] data = [0]; match (slice::get_mut(&mut data, 0)) { Option::Some(value) => { *value = 50; }, Option::None => {} }; return data[0]; }",
    );
    let compilation = check(
        "void invalid() { i32[1] data = [0]; auto result = slice::get_mut(&mut data, 0); match (result) { Option::Some(value) => { *value = 50; }, Option::None => {} }; }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-MATCH-MOVE")
    );
}

#[test]
fn returned_mutable_borrows_still_exclude_the_owner_and_other_results() {
    let compilation = check(
        "i32 main() { i32[1] data = [0]; match (slice::get_mut(&mut data, 0)) { Option::Some(value) => { data[0] = 7; *value = 50; }, Option::None => {} }; return data[0]; }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn contract_boundaries_reject_user_loops_and_transitive_unbounded_calls() {
    for source in [
        "void invalid() { contract { while (false) {} } }",
        "void invalid() { contract { for (usize i = 0; i < 2; i += 1) {} } }",
        "void repeat(bool c) { while (c) {} } void invalid() { contract { repeat(true); } }",
        "@effects(bounded) void repeat(bool c) { while (c) {} } void invalid() { contract { repeat(true); } }",
        "void recur() { recur(); } void invalid() { contract { recur(); } }",
        "void recur() { other(); } void other() { recur(); } void invalid() { contract { other(); } }",
        "void invalid() { contract { panic(\"failure\"); } }",
    ] {
        let compilation = check(source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-CONTRACT-CONTROL"),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
    accepted("i32 main() { usize i = 0; while (i < 2) { contract { i += 1; } } return 0; }");
    accepted(
        "i32 fixed() { return 3; } i32 main() { i32 value = 0; contract { value = fixed(); } return value; }",
    );
}

#[test]
fn deferred_mutation_keeps_its_loan_until_cleanup() {
    let compilation =
        check("void invalid() { i32 value = 0; defer { value = 1; } defer { value = 2; } }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics
    );
    accepted("void valid() { i32 value = 0; { defer { value = 1; } } { defer { value = 2; } } }");
}

#[test]
fn pointer_const_weakening_composes_std_operations_and_predicates() {
    accepted(
        "i32 main() { i32 value = 50; contract { auto p = ptr::as_mut_ptr(&mut value); auto q = ptr::offset(p, 0); ptr<const i32> readonly = q; return ptr::read(ptr::offset_const(readonly, 0)); } }",
    );
    accepted(
        "i32 read_word(ptr<i32> p) { contract { assume (ptr::Readable::<i32>(p, 1)) because \"device lease\"; assume (ptr::Initialized::<i32>(p, 1)) because \"device initialized\"; return ptr::read(p); } }",
    );
    for source in [
        "ptr<i32> invalid(ptr<const i32> value) { return value; }",
        "ptr<ptr<const i32>> invalid(ptr<ptr<i32>> value) { return value; }",
        "ptr<const ptr<const i32>> invalid(ptr<ptr<i32>> value) { return value; }",
    ] {
        let compilation = check(source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-TYPE-MISMATCH"),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn mir_const_conversion_cannot_forge_write_permission() {
    use cavo_compiler::{hir, mir};
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add(
            "conversion.cavo",
            "ptr<const i32> weaken(ptr<i32> value) { return value; }".into(),
        )
        .unwrap();
    compilation.parse(file);
    let (mut hir, mut program) = compilation
        .check_mir()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut changed = false;
    for body in &mut program.functions {
        for block in &mut body.blocks {
            for statement in &mut block.statements {
                if let mir::StatementKind::Assign {
                    destination,
                    value: mir::Rvalue::PointerToConst(value),
                } = &mut statement.kind
                {
                    *value = mir::Operand::Constant {
                        value: hir::Constant::Null,
                        ty: body.locals[destination.local.0 as usize].ty,
                    };
                    changed = true;
                }
            }
        }
    }
    assert!(changed);
    assert!(
        program
            .validate(&mut hir)
            .unwrap_err()
            .to_string()
            .contains("pointer const conversion")
    );
}

#[test]
fn frame_heap_permissions_are_snapshot_bound_and_do_not_implement_send() {
    use cavo_compiler::{hir, mir};
    let source = "@intrinsic(allocate) ptr<T> allocate<T>(usize count); @intrinsic(deallocate) void release<T>(ptr<T> p); i32 main() { contract { auto p = allocate::<i32>(1); ptr::initialize(p, 50); i32 value = ptr::take(p); release(p); return value; } }";
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("heap-frame.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let report = &program.analysis.contracts;
    report.validate_for(&program.mir, &program.hir).unwrap();
    for body in &mut program.mir.functions {
        for block in &mut body.blocks {
            if let mir::Terminator::Call { arguments, .. } = &mut block.terminator {
                for value in arguments {
                    if let mir::Operand::Constant {
                        value: hir::Constant::Integer { magnitude, .. },
                        ..
                    } = value
                    {
                        *magnitude += 1;
                    }
                }
            }
        }
    }
    assert!(
        report
            .validate_for(&program.mir, &program.hir)
            .unwrap_err()
            .contains("stale")
    );
    let rejected =
        check("void needs_send<T: Send>(T value) {} void invalid(ptr<i32> p) { needs_send(p); }");
    assert!(
        !rejected.diagnostics.is_empty(),
        "raw pointers gained a blanket Send implementation"
    );
}
