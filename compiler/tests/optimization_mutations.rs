use cavo_compiler::{Compilation, codegen, contracts::Assessment, hir, mir, mono};

// These tests exercise the same validated entry point as the native producer.
// The target string only selects layout. No LLVM tools are needed here.
const TARGET: &str = "x86_64-unknown-linux-gnu";
const CHECKED: &str = "i32 increment(i32 n) { return n + 1; } i32 main() { return increment(41); }";
const LOOP: &str = r#"
    i32 count(i32 n) {
        i32 total = 0;
        while (n > 0) { total += n; n -= 1; }
        return total;
    }
    i32 main() { return count(4); }
"#;

fn checked(source: &str) -> (Compilation, mono::Program) {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("mutation.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    codegen::emit(&mut program, &compilation.symbols, TARGET).unwrap();
    (compilation, program)
}

fn definition(compilation: &Compilation, program: &mono::Program, name: &str) -> hir::DefId {
    program
        .mir
        .functions
        .iter()
        .map(|body| body.definition)
        .find(|&id| compilation.symbols.get(program.hir.definitions[id].name) == name)
        .unwrap()
}

fn reject(compilation: &Compilation, program: &mut mono::Program, message: &str) {
    let error = codegen::emit(program, &compilation.symbols, TARGET)
        .err()
        .expect("the compiler accepted the mutated input");
    assert_eq!(error.code, "E-CODEGEN-INPUT", "{error:?}");
    assert!(error.message.contains(message), "{error:?}");
}

#[test]
fn removing_the_trap_edge_and_retaining_the_arithmetic_is_rejected() {
    let (compilation, mut program) = checked(CHECKED);
    let target = definition(&compilation, &program, "increment");
    let body = program
        .mir
        .functions
        .iter_mut()
        .find(|body| body.definition == target)
        .unwrap();
    let block = body
        .blocks
        .iter_mut()
        .find(|block| matches!(block.terminator, mir::Terminator::Checked { .. }))
        .unwrap();
    let old = std::mem::replace(&mut block.terminator, mir::Terminator::Abort);
    let mir::Terminator::Checked {
        value,
        destination,
        normal,
        ..
    } = old
    else {
        unreachable!()
    };
    block.statements.push(mir::Statement {
        kind: mir::StatementKind::Assign { destination, value },
        span: block.span,
    });
    block.terminator = mir::Terminator::Goto(normal);
    reject(&compilation, &mut program, "missing its explicit trap edge");
}

#[test]
fn moving_a_certified_use_before_the_guard_is_rejected() {
    let (compilation, mut program) = checked(CHECKED);
    let target = definition(&compilation, &program, "increment");
    let report = &mut program.analysis.contracts;
    let index = report
        .guards
        .iter()
        .position(|guard| guard.definition == target)
        .unwrap();
    let [check] = report.guards[index].checks.as_slice() else {
        panic!("fixture has one guard")
    };
    // Keep the MIR identity and the check itself. Only the alleged use moves.
    report.certificates[index].use_block = check.block;
    reject(
        &compilation,
        &mut program,
        "guard edges, operands or dependency versions no longer match",
    );
}

#[test]
fn a_raw_slice_guard_cannot_disappear_from_the_native_input() {
    let (compilation, mut program) = checked(
        r#"
        i32 get(&[i32] values, usize index) {
            contract { return ptr::read(ptr::slice_at(values, index)); }
        }
        i32 main() { return get(&[5, 7], 1); }
        "#,
    );
    let report = &mut program.analysis.contracts;
    assert!(
        report
            .obligations
            .iter()
            .any(|o| o.operation == "checked raw slice bounds")
    );
    report.obligations.retain(|o| {
        !o.components
            .iter()
            .any(|c| matches!(c.assessment, Assessment::Guarded(_)))
    });
    report.guards.clear();
    report.certificates.clear();
    reject(
        &compilation,
        &mut program,
        "a retained MIR check is missing its guard plan",
    );
}

#[test]
fn deleting_owned_cleanup_is_rejected() {
    let (compilation, mut program) = checked(
        r#"
        struct Token { i32 n; }
        impl Drop for Token { void drop(&mut self) {} }
        i32 main() {
            Token value = Token { n: 42 };
            return value.n;
        }
        "#,
    );
    let entry = definition(&compilation, &program, "main");
    let body = program
        .analysis
        .drops
        .functions
        .iter_mut()
        .find(|body| body.definition == entry)
        .unwrap();
    let block = body
        .blocks
        .iter_mut()
        .find(|block| matches!(block.terminator, mir::drop::Terminator::InvokeGlue { .. }))
        .expect("the real emitted cleanup must own a destructor call");
    let mir::drop::Terminator::InvokeGlue { next, .. } = block.terminator else {
        unreachable!()
    };
    block.terminator = mir::drop::Terminator::Goto(next);
    reject(
        &compilation,
        &mut program,
        "drop elaboration differs from its verified core MIR",
    );
}

fn loop_checkpoint<'p>(
    compilation: &Compilation,
    program: &'p mut mono::Program,
) -> &'p mut mir::Terminator {
    let target = definition(compilation, program, "count");
    &mut program
        .mir
        .functions
        .iter_mut()
        .find(|body| body.definition == target)
        .unwrap()
        .blocks
        .iter_mut()
        .find(|block| {
            matches!(
                &block.terminator,
                mir::Terminator::Poll {
                    reason: mir::PollReason::Loop,
                    ..
                }
            )
        })
        .expect("the checked loop must have a checkpoint")
        .terminator
}

#[test]
fn rerouting_cancellation_to_normal_progress_is_rejected() {
    let (compilation, mut program) = checked(LOOP);
    let mir::Terminator::Poll { normal, cancel, .. } = loop_checkpoint(&compilation, &mut program)
    else {
        unreachable!()
    };
    *cancel = *normal;
    reject(
        &compilation,
        &mut program,
        "checkpoint requires cancellation cleanup",
    );
}

#[test]
fn removing_a_loop_checkpoint_invalidates_the_preexisting_certificate() {
    let (compilation, mut program) = checked(LOOP);
    let checkpoint = loop_checkpoint(&compilation, &mut program);
    let mir::Terminator::Poll { normal, .. } = *checkpoint else {
        unreachable!()
    };
    *checkpoint = mir::Terminator::Goto(normal);
    // A matching Drop table alone cannot authorize reusing the old proof
    // after the CFG changed.
    program.analysis.drops = mir::drop::elaborate(&program.mir, &mut program.hir).unwrap();
    reject(
        &compilation,
        &mut program,
        "contract certificates are stale",
    );
}

#[test]
fn upgrading_an_assumption_to_proven_is_rejected() {
    let (compilation, mut program) = checked(
        r#"
        import std::ptr;
        i32 read_value(ptr<const i32> address) {
            contract {
                assume (ptr::Readable::<i32>(address, 1)) because "test premise";
                return ptr::read(address);
            }
        }
        i32 main() {
            i32 value = 42;
            return read_value(ptr::as_ptr(&value));
        }
        "#,
    );
    let report = &mut program.analysis.contracts;
    let component = report
        .obligations
        .iter_mut()
        .flat_map(|obligation| &mut obligation.components)
        .find(|component| matches!(component.assessment, Assessment::Assumed(_)))
        .expect("the read must carry its actual trust dependency");
    let Assessment::Assumed(id) = component.assessment else {
        unreachable!()
    };
    component.assessment = Assessment::Proven(id);
    reject(
        &compilation,
        &mut program,
        "assumed evidence was promoted to Proven",
    );
}
