use cavo_compiler::{Compilation, hir, mir, types::TyId};
use mir::borrow::{FindingKind, Verdict};
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod native_support;

fn typed(source: &str) -> (Compilation, hir::Program, mir::Program) {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("mir-borrow.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let mut hir = compilation
        .check_types()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mir = mir::lower(&mut hir).unwrap();
    mir.validate(&mut hir).unwrap();
    (compilation, hir, mir)
}

fn report(source: &str) -> mir::borrow::Report {
    let (_, mut hir, mir) = typed(source);
    mir::borrow::analyze(&mir, &mut hir).unwrap()
}

#[test]
fn recursive_scalar_field_updates_do_not_exhaust_the_origin_budget() {
    let fields = (0..160)
        .map(|index| format!("i32 field_{index};\n"))
        .collect::<String>();
    let updates = (0..160)
        .map(|index| format!("if (step > {index}) {{ vm.field_{index} = step; }}\n"))
        .collect::<String>();
    let source = format!(
        "struct Vm {{ {fields} }}
        i32 right(&mut Vm vm, i32 step) {{
            if (step == 0) {{ return vm.field_0; }}
            return left(&mut *vm, step - 1);
        }}
        i32 left(&mut Vm vm, i32 step) {{
            {updates}
            if (step == 0) {{ return vm.field_0; }}
            return right(&mut *vm, step - 1);
        }}"
    );
    let checked = report(&source);
    assert!(
        checked
            .functions
            .iter()
            .all(|body| body.verdict == Verdict::Established),
        "{:?}",
        checked
            .functions
            .iter()
            .map(|body| &body.gaps)
            .collect::<Vec<_>>(),
    );

    let conflict = report(&format!(
        "{source}
        i32 conflict(&mut Vm vm) {{
            auto held = &vm.field_0;
            auto changed = left(&mut *vm, 2);
            return *held + changed;
        }}"
    ));
    assert!(
        conflict
            .functions
            .iter()
            .flat_map(|body| &body.findings)
            .any(|finding| finding.kind == FindingKind::Conflict)
    );
}

#[test]
fn checked_distinct_index_arguments_allow_two_live_element_borrows() {
    let source = "
        void update(&mut [i32] values, usize first, usize second) {
            if (first == second) { return; }
            auto saved = second;
            auto left = &mut values[first];
            auto right = &mut values[saved];
            *left = 7;
            *right = 9;
        }
        i32 main() {
            i32[2] values = [0, 0];
            update(&mut values, 1, 1);
            if (values[1] != 0) { return 1; }
            update(&mut values, 1, 0);
            return values[0] + values[1] - 16;
        }";
    let (mut compilation, mut hir, mir) = typed(source);
    let report = mir::borrow::analyze(&mir, &mut hir).unwrap();
    assert!(
        report
            .functions
            .iter()
            .all(|body| body.verdict == Verdict::Established),
        "{report:#?}"
    );
    assert!(
        compilation.check_mir().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
    let image = native_support::Image::new();
    if image.build(source, cavo_compiler::native::Optimization::O2) {
        image.run();
    }
}

#[test]
fn distinctness_does_not_cross_a_branch_join_or_apply_to_replaced_indices() {
    let borrow = "auto left = &mut values[first]; auto right = &mut values[second];
                  *left = 7; *right = 9;";
    for body in [
        format!("if (first != second) {{}} {borrow}"),
        format!("if (first != second) {{ second = first; {borrow} }}"),
        format!("if (first != second) {{}} else {{ {borrow} }}"),
        format!(
            "if (first != second) {{ {{ auto alias = &mut second; *alias = first; }} {borrow} }}"
        ),
    ] {
        let report = report(&format!(
            "void update(&mut [i32] values, usize first, usize second) {{ {body} }}"
        ));
        assert!(
            report.functions[0]
                .findings
                .iter()
                .any(|item| item.kind == FindingKind::Conflict),
            "{body}\n{report:#?}"
        );
    }
}

#[test]
fn loop_back_edges_revisit_borrows_from_later_branches() {
    let source = "
        i32 inspect(bool repeat, bool choose, bool delayed) {
            i32 left = 0;
            i32 right = 0;
            &i32 view = &right;
            while (repeat) {
                left = 1;
                i32 seen = *view;
                if (choose) { view = &right; }
                else if (delayed) { view = &left; }
                repeat = seen < 2;
            }
            return *view;
        }";
    let (compilation, mut hir, mir) = typed(source);
    let result = mir::borrow::analyze(&mir, &mut hir).unwrap();
    assert!(
        result.functions[0].findings.iter().any(|finding| {
            finding.kind == FindingKind::Conflict
                && compilation
                    .sources
                    .file(finding.span.file)
                    .slice(finding.span)
                    .trim_end_matches(';')
                    == "left = 1"
        }),
        "{result:#?}"
    );
    let valid = report(&source.replace("view = &left", "view = &right"));
    assert_eq!(
        valid.functions[0].verdict,
        Verdict::Established,
        "{valid:#?}"
    );
}

#[test]
fn temporary_storage_expiration_is_a_lifetime_failure_not_a_self_conflict() {
    for source in [
        "i32 main() { &i32 r = &0; return *r; }",
        "i32 inc(i32 n) { return n + 1; } i32 main() { auto r = &inc; return (*r)(41); }",
    ] {
        let report = report(source);
        let findings: Vec<_> = report.functions.iter().flat_map(|f| &f.findings).collect();
        assert!(
            findings
                .iter()
                .any(|f| f.kind == FindingKind::DanglingReference),
            "{source}\n{report:#?}"
        );
        assert!(
            !findings.iter().any(|f| f.kind == FindingKind::Conflict),
            "{source}\n{report:#?}"
        );
    }
}

#[test]
fn named_owners_and_same_expression_temporary_borrows_stay_valid() {
    for source in [
        "i32 main() { i32 value = 42; &i32 r = &value; return *r; }",
        "i32 read(&i32 p) { return *p; } i32 main() { return read(&42); }",
        "i32 inc(i32 n) { return n + 1; } i32 main() { return (*(&inc))(41); }",
        "i32 main() { auto unused = &0; return 42; }",
    ] {
        let report = report(source);
        assert!(
            report
                .functions
                .iter()
                .all(|f| f.verdict == Verdict::Established),
            "{source}\n{report:#?}"
        );
    }
}

#[test]
fn source_storage_expiration_keeps_the_concrete_owner_and_lifetime_verdict() {
    for scope in [
        "{ i32 local = 5; r = &local; }",
        "while (true) { i32 local = 5; r = &local; break; }",
    ] {
        let source = format!("i32 main() {{ i32 keep = 7; &i32 r = &keep; {scope} return *r; }}");
        let report = report(&source);
        let main = &report.functions[0];
        assert_eq!(main.verdict, Verdict::Rejected, "{report:#?}");
        assert!(
            main.findings
                .iter()
                .any(|f| f.kind == FindingKind::DanglingReference
                    && f.owner.is_some()
                    && f.loan.is_some()),
            "{report:#?}"
        );
        assert!(
            !main
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::Conflict),
            "{report:#?}"
        );
    }
}

#[test]
fn replacing_a_borrowed_source_value_is_still_a_conflict() {
    let source = "struct Owner { i32 n; } impl Drop for Owner { void drop(&mut self) {} } i32 main() { Owner value = Owner { n: 1 }; auto view = &value; value = Owner { n: 2 }; return view.n; }";
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("replacement.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let mut hir = compilation.check_types().unwrap();
    let mir = mir::lower(&mut hir).unwrap();
    let report = mir::borrow::analyze(&mir, &mut hir).unwrap();
    let main = report
        .functions
        .iter()
        .find(|f| compilation.symbols.get(hir.definitions[f.definition].name) == "main")
        .unwrap();
    assert_eq!(main.verdict, Verdict::Rejected, "{main:#?}");
    assert!(
        main.findings
            .iter()
            .any(|f| f.kind == FindingKind::Conflict),
        "{main:#?}"
    );
    assert!(
        !main
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DanglingReference),
        "{main:#?}"
    );
}

#[test]
fn direct_loans_end_at_their_last_mir_use() {
    let report = report(
        "i32 f() { i32 value = 1; &mut i32 reference = &mut value; *reference = 2; value = 3; return value; }",
    );
    assert_eq!(
        report.functions[0].verdict,
        Verdict::Established,
        "{report:#?}"
    );
    assert_eq!(report.functions[0].loans.len(), 1);
    assert!(report.dump().contains("not a native certificate"));
}

#[test]
fn indexing_reads_the_reference_cell_without_reading_the_whole_array() {
    let bad = report(
        "void f() { i32[4] data = [0; 4]; &mut i32[4] p = &mut data; auto held = &mut p; p[0] = 2; (*held)[1] = 3; }",
    );
    assert_eq!(bad.functions[0].verdict, Verdict::Rejected, "{bad:#?}");
    assert!(
        bad.functions[0]
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::Conflict)
    );
    let good = report(
        "void f() { i32[4] data = [0; 4]; &mut i32[4] p = &mut data; auto held = &mut p; (*held)[0] = 2; p[1] = 3; }",
    );
    assert_eq!(good.functions[0].verdict, Verdict::Established, "{good:#?}");
}

#[test]
fn later_use_witness_tracks_the_conflicting_loan_and_keeps_the_write_primary() {
    let source = "void f() { i32 x = 0; i32 y = 0; auto a = &mut x; auto b = &mut y; x = 1; i32 unrelated = *b; i32 retained = *a; }";
    for source in [
        source.to_owned(),
        source.replace(
            "i32 unrelated = *b;",
            "i32 unrelated = *b; if (false) { i32 unreachable = *a; }",
        ),
    ] {
        let report = report(&source);
        let conflicts: Vec<_> = report.functions[0]
            .findings
            .iter()
            .filter(|finding| finding.kind == FindingKind::Conflict)
            .collect();
        assert_eq!(conflicts.len(), 1, "{report:#?}");
        let finding = conflicts[0];
        assert_eq!(finding.span.start as usize, source.find("x = 1").unwrap());
        let later = finding.later_use.expect("same-loan later use");
        let retained = source.find("i32 retained").unwrap() as u32;
        assert!(later.start >= retained, "{later:?}: {source}");
        assert!(source[later.start as usize..later.end as usize].contains('a'));
    }
}

#[test]
fn source_use_hints_do_not_cross_a_new_loop_admission_generation() {
    let source = "void child(&mut i32 n) {} void f() { i32 n = 0; scope { for (usize i = 0; i < 4; i += 1) { n = 1; auto r = spawn child(&mut n); match (move r) { Result::Ok(t) => { t.ignore_result(); }, Result::Err(e) => { auto keep = move e; } }; } } }";
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("generation.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let mut hir = compilation.check_types().unwrap();
    let mir = mir::lower(&mut hir).unwrap();
    let report = mir::borrow::analyze(&mir, &mut hir).unwrap();
    let conflicts: Vec<_> = report
        .functions
        .iter()
        .flat_map(|function| &function.findings)
        .filter(|finding| {
            finding.kind == FindingKind::Conflict
                && finding.span.start as usize == source.find("n = 1").unwrap()
        })
        .collect();
    assert!(!conflicts.is_empty(), "{report:#?}");
    assert!(
        conflicts.iter().all(|finding| finding.later_use.is_none()),
        "{conflicts:#?}"
    );
}

#[test]
fn structural_drop_does_not_read_trivial_sibling_fields_or_variants() {
    let declarations = "@lang(drop) trait Drop { void drop(&mut self); } struct Note { i32 value; } impl Drop for Note { void drop(&mut self) { self.value = 0; } } struct Wrap<'a> { &'a mut i32 reference; Note other; } struct Generic<T> { T reference; Note other; } enum Choice<'a> { Ref(&'a mut i32), Owned(Note) }";
    for value in [
        "Wrap { reference: &mut n, other: Note { value: 0 } }",
        "Generic { reference: &mut n, other: Note { value: 0 } }",
        "Choice::Ref(&mut n)",
        "[Wrap { reference: &mut n, other: Note { value: 0 } }]",
    ] {
        let report = report(&format!(
            "{declarations} void f() {{ i32 n = 0; auto value = {value}; n = 1; }}"
        ));
        assert_eq!(
            report.functions.last().unwrap().verdict,
            Verdict::Established,
            "{value}: {report:#?}"
        );
    }
}

#[test]
fn ordinary_uses_dominate_cleanup_liveness_in_either_successor_order() {
    let declarations = "@lang(drop) trait Drop { void drop(&mut self); } struct Note { i32 value; } impl Drop for Note { void drop(&mut self) { self.value = 0; } } struct Wrap<'a> { &'a mut i32 reference; Note other; }";
    for branch in [
        "if (choose) { *value.reference = 2; } else {}",
        "if (choose) {} else { *value.reference = 2; }",
    ] {
        let report = report(&format!(
            "{declarations} void f(bool choose) {{ i32 n = 0; auto value = Wrap {{ reference: &mut n, other: Note {{ value: 0 }} }}; n = 1; {branch} }}"
        ));
        assert_eq!(
            report.functions.last().unwrap().verdict,
            Verdict::Rejected,
            "{report:#?}"
        );
    }
}

#[test]
fn a_future_reference_use_rejects_an_intervening_write_on_mir() {
    // check_types deliberately bypasses the earlier HIR borrow analyzer.
    let report =
        report("i32 f() { i32 value = 1; &i32 reference = &value; value = 2; return *reference; }");
    assert_eq!(report.functions[0].verdict, Verdict::Rejected);
    assert!(
        report.functions[0]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::Conflict)
    );
}

#[test]
fn record_field_loans_preserve_disjoint_storage() {
    let report = report(
        "struct Pair { i32 left; i32 right; } i32 f() { Pair pair = Pair { left: 1, right: 2 }; &mut i32 reference = &mut pair.left; pair.right = 3; *reference = 4; return pair.right; }",
    );
    assert_eq!(
        report.functions[0].verdict,
        Verdict::Established,
        "{report:#?}"
    );
}

#[test]
fn reborrows_suspend_the_parent_until_the_childs_last_use() {
    let good = report(
        "i32 f() { i32 value = 1; &mut i32 parent = &mut value; &mut i32 child = &mut *parent; *child = 2; *parent = 3; return value; }",
    );
    assert_eq!(good.functions[0].verdict, Verdict::Established, "{good:#?}");
    let bad = report(
        "i32 f() { i32 value = 1; &mut i32 parent = &mut value; &mut i32 child = &mut *parent; *parent = 3; return *child; }",
    );
    assert_eq!(bad.functions[0].verdict, Verdict::Rejected);
}

#[test]
fn defer_captures_keep_nested_reference_capabilities_live() {
    let good = report(
        "i32 f() { i32 value = 1; &mut i32 reference = &mut value; defer { *reference = 3; } return 7; }",
    );
    assert_eq!(good.functions[0].verdict, Verdict::Established, "{good:#?}");
    let bad = report(
        "i32 f() { i32 value = 1; &mut i32 reference = &mut value; defer { *reference = 3; } value = 2; return value; }",
    );
    assert_eq!(bad.functions[0].verdict, Verdict::Rejected, "{bad:#?}");
}

#[test]
fn returning_a_local_reference_is_rejected_on_cleanup_edges() {
    let report = report("&'static i32 f() { i32 value = 1; return &value; }");
    assert_eq!(report.functions[0].verdict, Verdict::Rejected);
    assert!(
        report.functions[0]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::LocalEscape)
    );
}

#[test]
fn direct_source_reference_calls_are_established_from_mir_summaries() {
    let report = report(
        "&i32 identity(&i32 value) { return value; } i32 f(&i32 value) { &i32 result = identity(value); return *result; }",
    );
    assert_eq!(
        report.functions[1].verdict,
        Verdict::Established,
        "{report:#?}"
    );
    assert!(report.functions[1].gaps.is_empty());
    assert!(report.functions[1].assumptions.is_empty());
}

fn local_named(compilation: &Compilation, body: &mir::Body, name: &str) -> mir::LocalId {
    let index = body
        .locals
        .iter()
        .position(|local| {
            local
                .name
                .is_some_and(|symbol| compilation.symbols.get(symbol) == name)
        })
        .unwrap();
    mir::LocalId(index as u32)
}

#[test]
fn sibling_reborrows_use_typed_record_and_union_footprints() {
    let record = report(
        "struct Pair { i32 x; i32 y; } void f(&mut Pair pair) { auto x = &mut pair.x; auto y = &mut pair.y; *x += *y; }",
    );
    assert_eq!(
        record.functions[0].verdict,
        Verdict::Established,
        "{record:#?}"
    );
    let union = report(
        "union Bits { i32 x; i32 y; } void f(&mut Bits bits) { contract { auto x = &mut bits.x; auto y = &mut bits.y; *x += 1; *y += 1; } }",
    );
    assert_eq!(union.functions[0].verdict, Verdict::Rejected, "{union:#?}");
    assert!(
        union.functions[0]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::Conflict)
    );
}

#[test]
fn shared_reference_writes_cannot_be_introduced_by_a_mir_transform() {
    let (compilation, mut hir, mut mir) = typed(
        "i32 f() { i32 value = 1; &i32 reference = &value; i32 other = 0; other = 2; return *reference; }",
    );
    let body = &mut mir.functions[0];
    let other = local_named(&compilation, body, "other");
    let reference = local_named(&compilation, body, "reference");
    for statement in body
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.statements)
    {
        if let mir::StatementKind::Assign {
            value: mir::Rvalue::AddressOf(place),
            ..
        } = &mut statement.kind
            && place.local == other
        {
            *place = mir::Place::local(reference).project(mir::Projection::Deref);
        }
    }
    let report = mir::borrow::analyze(&mir, &mut hir).unwrap();
    assert_eq!(report.functions[0].verdict, Verdict::Rejected);
    assert!(
        report.functions[0]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::SharedWrite)
    );
}

#[test]
fn a_shared_outer_reference_does_not_grant_nested_exclusive_write_permission() {
    let (_, mut hir, mut mir) = typed("i32 f(& &mut i32 reference) { return **reference; }");
    let body = &mut mir.functions[0];
    let parameter = mir::LocalId(1);
    let place = mir::Place::local(parameter)
        .project(mir::Projection::Deref)
        .project(mir::Projection::Deref);
    let ty = hir.functions[0].result;
    let entry = &mut body.blocks[body.entry.0 as usize];
    entry.statements.push(mir::Statement {
        kind: mir::StatementKind::Assign {
            destination: place,
            value: mir::Rvalue::Use(mir::Operand::Constant {
                value: hir::Constant::Integer {
                    magnitude: 3,
                    negative: false,
                },
                ty,
            }),
        },
        span: entry.span,
    });
    let report = mir::borrow::analyze(&mir, &mut hir).unwrap();
    assert_eq!(report.functions[0].verdict, Verdict::Rejected);
    assert!(
        report.functions[0]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::SharedWrite)
    );
}

#[test]
fn panic_cleanup_uses_participate_in_mir_loan_liveness() {
    let (compilation, mut hir, mut mir) = typed(
        "extern \"C\" { @effects(*) void tick(); } i32 f() { i32 value = 1; &i32 reference = &value; tick(); return *reference; }",
    );
    let body = &mut mir.functions[0];
    let owner = local_named(&compilation, body, "value");
    let reference = local_named(&compilation, body, "reference");
    let panic = body
        .blocks
        .iter()
        .find_map(|block| match block.terminator {
            mir::Terminator::Call { panic, .. } => Some(panic),
            _ => None,
        })
        .unwrap();
    let ty = body.local(owner).ty;
    let span = body.block(panic).span;
    let write = mir::StatementKind::Assign {
        destination: mir::Place::local(owner),
        value: mir::Rvalue::Use(mir::Operand::Constant {
            value: hir::Constant::Integer {
                magnitude: 9,
                negative: false,
            },
            ty,
        }),
    };
    let read = mir::StatementKind::Assign {
        destination: mir::Place::local(body.return_local),
        value: mir::Rvalue::Use(mir::Operand::Copy(
            mir::Place::local(reference).project(mir::Projection::Deref),
        )),
    };
    body.blocks[panic.0 as usize].statements.splice(
        0..0,
        [
            mir::Statement { kind: write, span },
            mir::Statement { kind: read, span },
        ],
    );
    assert_ne!(ty, TyId::VOID);
    let report = mir::borrow::analyze(&mir, &mut hir).unwrap();
    assert_eq!(report.functions[0].verdict, Verdict::Rejected);
    assert!(
        report.functions[0]
            .findings
            .iter()
            .any(|finding| finding.block == panic && finding.kind == FindingKind::Conflict)
    );
}

#[test]
fn disjoint_constant_array_indices_borrow_independently_while_overlaps_still_conflict() {
    for valid in [
        "void swap(&mut i32 a, &mut i32 b) { i32 t = *a; *a = *b; *b = t; } \
         i32 f() { i32[3] xs = [1, 2, 3]; swap(&mut xs[0], &mut xs[1]); return xs[0]; }",
        "void swap(&mut i32 a, &mut i32 b) {} \
         void f(i32[3][2] grid) { swap(&mut grid[0][1], &mut grid[0][2]); swap(&mut grid[0][0], &mut grid[1][0]); }",
        "struct Pair { i32 a; i32 b; } \
         void both(&mut i32 x, &mut i32 y) {} \
         void f(Pair[2] xs) { both(&mut xs[0].a, &mut xs[0].b); both(&mut xs[0].a, &mut xs[1].a); }",
        "i32 f() { i32[2] xs = [10, 20]; auto r = &mut xs[0]; xs[1] = 30; *r = 40; return xs[0] + xs[1]; }",
        "void f(&mut [i32] slice) { auto a = &mut slice[0]; auto b = &mut slice[1]; *a = 1; *b = 2; }",
    ] {
        let rep = report(valid);
        assert!(
            rep.functions
                .iter()
                .all(|f| f.verdict == Verdict::Established),
            "{valid}\n{rep:#?}"
        );
    }

    for invalid in [
        "void swap(&mut i32 a, &mut i32 b) {} \
         void f() { i32[2] xs = [1, 2]; swap(&mut xs[0], &mut xs[0]); }",
        "void swap(&mut i32 a, &mut i32 b) {} \
         void f(usize i) { i32[2] xs = [1, 2]; swap(&mut xs[0], &mut xs[i]); }",
        "void f(usize i) { i32[2] xs = [1, 2]; auto r = &mut xs[0]; xs[i] = 3; *r = 4; }",
        "void f() { i32[2] xs = [1, 2]; auto r = &mut xs[0]; xs = [3, 4]; *r = 5; }",
        "void f(i32[2] xs) { auto r = &mut xs[0]; auto whole = &xs; *r = 1; i32 x = (*whole)[1]; }",
    ] {
        let rep = report(invalid);
        assert!(
            rep.functions.iter().any(|f| f.verdict == Verdict::Rejected
                && f.findings
                    .iter()
                    .any(|item| item.kind == FindingKind::Conflict)),
            "{invalid}\n{rep:#?}"
        );
    }

    // Provenance through constant index on an array of references must never lose local escape checks.
    let escape =
        report("&i32 bad() { i32 local = 1; auto refs = [&local, &local]; return refs[0]; }");
    assert_eq!(
        escape.functions[0].verdict,
        Verdict::Rejected,
        "{escape:#?}"
    );
    assert!(
        escape.functions[0]
            .findings
            .iter()
            .any(|item| item.kind == FindingKind::DanglingReference),
        "{escape:#?}"
    );
}
