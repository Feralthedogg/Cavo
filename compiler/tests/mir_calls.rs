use cavo_compiler::{Compilation, external, hir, mir};
use mir::borrow::{FindingKind, GapKind, Verdict};

fn parsed(source: &str) -> Compilation {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("mir-calls.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn analyze(source: &str) -> mir::borrow::Report {
    let mut compilation = parsed(source);
    let mut hir = compilation
        .check_types()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let core = mir::lower(&mut hir).unwrap();
    mir::borrow::analyze(&core, &mut hir).unwrap()
}

fn established(report: &mir::borrow::Report) {
    assert!(
        report
            .functions
            .iter()
            .all(|function| function.verdict == Verdict::Established),
        "{report:#?}"
    );
}

#[test]
fn typed_unknown_callbacks_have_scalar_and_reference_frames() {
    for source in [
        "i32 f(fn(i32) -> i32 op) { return op(42); }",
        "i32 f(for<'a> fn(&'a mut i32) -> &'a mut i32 op) { i32 n = 0; auto p = op(&mut n); *p = 42; return n; }",
    ] {
        established(&analyze(source));
    }
}

#[test]
fn mutable_places_reborrow_as_shared_for_fixed_and_inferred_arguments() {
    let source = r#"
        i32 read(&i32 value) { return *value; }
        i32 generic_read<T>(&T value) { return 2; }
        i32 apply(fn(&i32) -> i32 callback, &mut i32 value) {
            i32 sum = read(value) + generic_read(value) + callback(value);
            *value = sum;
            return *value;
        }
    "#;
    established(&analyze(source));
}

#[test]
fn shared_argument_reborrow_prevents_overlapping_mutation() {
    let report = analyze(
        "void store(&i32 source, &mut i32 target) { *target = *source; }
         void bad(&mut i32 value) { store(value, value); }",
    );
    assert!(
        report
            .functions
            .iter()
            .any(|f| f.verdict == Verdict::Rejected),
        "{report:#?}"
    );
}

const GENERIC_TAG_READ: &str = r#"
    pub enum State<T> { Empty, Ready(T) }
    bool ready<T>(&State<T> state) {
        return match (*state) { .Empty => false, .Ready(_) => true };
    }
"#;

#[test]
fn generic_tag_reads_only_require_the_receiver_origin() {
    let read = r#"
        bool inspect(&i32 value) {
            State<&i32> state = State::Ready(value);
            return ready(&state);
        }
    "#;
    for definitions in [
        GENERIC_TAG_READ.to_owned(),
        GENERIC_TAG_READ.replace("bool ready", "@effects() @bounded pub bool ready"),
    ] {
        established(&analyze(&format!("{definitions}{read}")));
    }

    let conflicting_write = r#"
        bool inspect(&mut State<i32> state) {
            auto view = &*state;
            *state = State::Empty;
            return ready(view);
        }
    "#;
    let report = analyze(&format!("{GENERIC_TAG_READ}{conflicting_write}"));
    assert!(
        report.functions.iter().any(|function| function
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::Conflict)),
        "{report:#?}"
    );
}

#[test]
fn scalar_queries_do_not_read_opaque_generic_pointee_values() {
    let source = r#"
        struct Observed<T> { i32 tag; T item; }
        i32 read_tag<T>(&Observed<T> value) { return value.tag; }
        i32 inspect(for<'a> fn(&'a mut Observed<i32>) -> &'a f32 opaque,
                    &mut Observed<i32> value) {
            _ = opaque(&mut *value);
            return read_tag(&*value);
        }
    "#;
    let report = analyze(source);
    assert_eq!(report.functions.len(), 2, "{report:#?}");
    assert_eq!(report.functions[0].verdict, Verdict::Established);
    let caller = &report.functions[1];
    assert_eq!(caller.verdict, Verdict::Unknown);
    let [gap] = caller.gaps.as_slice() else {
        panic!("expected only the opaque call gap, got {caller:#?}");
    };
    assert_eq!(gap.kind, GapKind::CallReferenceEffects);
    assert_eq!(
        &source[gap.span.start as usize..gap.span.end as usize],
        "opaque(&mut *value)"
    );
}

#[test]
fn opaque_generic_stores_and_returns_keep_their_coverage_gaps() {
    let store = analyze(
        "enum State<T> { Empty, Ready(T) } void clear<T>(&mut State<T> state) { *state = State::Empty; }",
    );
    assert!(store.functions.iter().any(|function| {
        function
            .gaps
            .iter()
            .any(|gap| gap.kind == GapKind::ExternalReferenceStore)
    }));

    let returned = analyze("T forward<T>(T value) { return move value; }");
    assert!(returned.functions.iter().any(|function| {
        function
            .gaps
            .iter()
            .any(|gap| gap.kind == GapKind::ReturnRegion)
    }));
}

#[test]
fn public_generic_instances_complete_their_concrete_reference_frames() {
    let report = analyze(
        r#"
        @lang(copy) pub trait Copy {}
        enum Entry { Initial, Ready }
        impl Copy for Entry {}
        pub struct Slot<T> { T payload; }
        @effects(*) pub Slot<T> make_slot<T: Copy>(T value) { return Slot { payload: value }; }
        @effects(*) pub void replace<T: Copy>(&mut Slot<T> slot, T value) { slot.payload = value; }

        i32 inspect() {
            auto slot = make_slot(Entry::Initial);
            replace(&mut slot, Entry::Initial);
            replace(&mut slot, Entry::Ready);
            return match (slot.payload) { .Initial => 1, .Ready => 0 };
        }
        i32 main() { return inspect(); }
        "#,
    );
    assert_eq!(report.functions.len(), 4, "{report:#?}");
    assert!(
        report.functions[2..]
            .iter()
            .all(|function| function.verdict == Verdict::Established),
        "{report:#?}"
    );
}

#[test]
fn public_generic_instances_keep_conservative_writes() {
    let report = analyze(
        r#"
        @effects(*) pub void update<'a, T>(&mut &'a i32 slot, &'a i32 value, T tag) {}
        i32 inspect() {
            i32 first = 1;
            i32 second = 2;
            auto slot = &first;
            update(&mut slot, &second, 7);
            second = 42;
            return *slot;
        }
        "#,
    );
    assert!(
        report.functions[1]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::Conflict),
        "{report:#?}"
    );
}

#[test]
fn public_generic_instances_trace_shared_views_in_by_value_arguments() {
    let definition = r#"
        struct View<'a> { &'a i32 value; }
        @effects(*) pub void consume_view<T>(T view) {}
        i32 inspect() {
            i32 value = 7;
            auto view = View { value: &value };
    "#;
    let accepted = analyze(&format!(
        "{definition} consume_view(move view); value = 42; return value; }}"
    ));
    assert_eq!(
        accepted.functions[1].verdict,
        Verdict::Established,
        "{accepted:#?}"
    );
    let rejected = analyze(&format!(
        "{definition} value = 42; consume_view(move view); return value; }}"
    ));
    assert!(
        rejected.functions[1]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::Conflict),
        "{rejected:#?}"
    );
}

#[test]
fn public_generic_instances_replay_writes_through_captured_unique_views() {
    let report = analyze(
        r#"
        struct View<'a> { &'a mut i32 value; }
        @effects(*) pub void consume_view<T>(T view) {}
        void inspect(&mut i32 value) {
            auto view = View { value: &mut *value };
            consume_view(move view);
        }
        "#,
    );
    let caller = &report.functions[1];
    assert_eq!(caller.verdict, Verdict::Established, "{caller:#?}");
    let summary = report
        .summaries
        .iter()
        .find(|summary| summary.definition == caller.definition)
        .unwrap();
    assert!(summary.accesses.iter().any(|access| access.write));
    assert!(
        summary
            .normal
            .as_ref()
            .unwrap()
            .writes
            .iter()
            .any(|write| write.target.input == 0 && write.target.path.is_empty()),
        "{summary:#?}"
    );
}

#[test]
fn public_generic_instances_preserve_gaps_for_captured_reference_slots() {
    let report = analyze(
        r#"
        struct View<'a, 'b> { &'a mut &'b i32 pointer; }
        @effects(*) pub void consume_view<T>(T view) {}
        i32 inspect() {
            i32 value = 7;
            auto slot = &value;
            auto view = View { pointer: &mut slot };
            consume_view(move view);
            return *slot;
        }
        "#,
    );
    let caller = &report.functions[1];
    assert_eq!(caller.verdict, Verdict::Unknown, "{caller:#?}");
    assert!(
        caller
            .gaps
            .iter()
            .any(|gap| gap.kind == GapKind::CallReferenceEffects),
        "{caller:#?}"
    );
}

#[test]
fn public_generic_instances_keep_declaration_lifetime_preconditions() {
    let definition = r#"
        @effects(*) pub void require<'a, 'b, T>(&'a i32 x, &mut &'b i32 slot, T tag)
            where 'a: 'b { *slot = x; }
    "#;
    let caller = "void caller<'a, 'b>(&'a i32 x, &mut &'b i32 slot)";
    let body = "{ require(x, slot, 7); }";
    let good = analyze(&format!("{definition} {caller} where 'a: 'b {body}"));
    assert_eq!(good.functions[1].verdict, Verdict::Established, "{good:#?}");
    let bad = analyze(&format!("{definition} {caller} {body}"));
    assert!(
        bad.functions[1]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::CallRegionBound),
        "{bad:#?}"
    );
}

#[test]
fn signature_returns_do_not_erase_local_owners_or_active_loans() {
    for source in [
        "&'a i32 bad<'a>(for<'b> fn(&'b i32) -> &'b i32 op) { i32 n = 0; return op(&n); }",
        "i32 bad(for<'a> fn(&'a mut i32) -> &'a mut i32 op) { i32 n = 0; auto p = op(&mut n); n = 3; return *p; }",
    ] {
        let report = analyze(source);
        assert!(
            report
                .functions
                .iter()
                .any(|f| f.verdict == Verdict::Rejected),
            "{source}\n{report:#?}"
        );
    }
}

#[test]
fn missing_structural_return_mapping_is_not_static_evidence() {
    for source in [
        "i32 f(for<'a> fn(&'a str) -> &'a i32 op, &str text) { return *op(text); }",
        "i32 f(for<'a> fn(&'a i32, &'a str) -> &'a i32 op, &i32 n, &str text) { return *op(n, text); }",
    ] {
        let report = analyze(source);
        assert!(
            report.functions.iter().any(|f| f
                .gaps
                .iter()
                .any(|g| g.kind == GapKind::CallReferenceEffects)),
            "{report:#?}"
        );
    }
}

#[test]
fn indirect_calls_keep_heterogeneous_return_fields_and_independent_lifetimes() {
    established(&analyze(
        r#"
        struct Lease<'a> { &'a mut i32 value; &'a i64 stamp; }
        type Worker = for<'a, 'b> fn(Lease<'a>, &'b i64) -> Lease<'a>;
        Lease<'a> relay<'a>(Worker worker, Lease<'a> lease) {
            i64 bonus = 1;
            return worker(move lease, &bonus);
        }
    "#,
    ));
}

#[test]
fn signature_writes_preserve_all_possible_nested_reference_owners() {
    let base = "i32 f(for<'a> fn(&mut &'a i32, &'a i32) -> void op) { i32 old = 1; i32 fresh = 2; &i32 slot = &old; op(&mut slot, &fresh); return *slot; }";
    established(&analyze(base));
    for name in ["old", "fresh"] {
        let source = base.replace("return *slot", &format!("{name} = 3; return *slot"));
        let report = analyze(&source);
        assert!(
            report
                .functions
                .iter()
                .any(|f| f.verdict == Verdict::Rejected),
            "{name}: {report:#?}"
        );
    }
}

#[test]
fn known_inactive_enum_payloads_need_no_reference_origin() {
    let source = "enum Maybe<'a> { Some(&'a i32), None } struct Holder<'a> { Maybe<'a> value; } @effects() i32 inspect<'a, 'b>(&'a Holder<'b> holder) { return match (holder.value) { Maybe::Some(ref value) => **value, Maybe::None => 0 }; } i32 f() { Holder<'static> holder = Holder { value: Maybe::None }; return inspect(&holder); }";
    established(&analyze(source));
}

#[test]
fn variant_joins_and_reference_replacements_keep_active_loans() {
    let definitions = "enum Maybe<'a> { Some(&'a mut i32), None } void inspect<'a>(&Maybe<'a> value) { match (*value) { Maybe::Some(ref reference) => { i32 n = **reference; }, Maybe::None => {} }; }";
    for body in [
        "void f<'a>(bool c, &'a mut i32 x) { Maybe<'a> value = Maybe::None; if (c) { value = Maybe::Some(&mut *x); } *x = 9; inspect(&value); }",
        "void set<'a>(&mut Maybe<'a> slot, &'a mut i32 x) { *slot = Maybe::Some(move x); } void f<'a>(&'a mut i32 x) { Maybe<'a> value = Maybe::None; set(&mut value, &mut *x); *x = 9; inspect(&value); }",
    ] {
        let report = analyze(&format!("{definitions} {body}"));
        assert!(
            report
                .functions
                .iter()
                .flat_map(|f| &f.findings)
                .any(|f| matches!(f.kind, FindingKind::Conflict | FindingKind::LoopConflict)),
            "{body}\n{report:#?}"
        );
    }
}

#[test]
fn incomplete_generic_shapes_retain_known_local_origins() {
    for source in [
        "T identity<T>(T value) { return move value; } trait Marker {} &'a i32 bad<'a>(&'a i32 input) { i32 local = 1; return identity(&local); }",
        "@lang(copy) pub trait Copy {} @effects(*) pub T identity<T: Copy>(T value) { return value; } &'a i32 bad<'a>(&'a i32 input) { i32 local = 1; return identity(&local); }",
        "struct Hold<T> { T value; } Hold<T> wrap<T>(T value) { return Hold { value: move value }; } trait Marker {} &'a i32 bad<'a>(&'a i32 input) { i32 local = 1; auto held = wrap(&local); return held.value; }",
    ] {
        let mut compilation = parsed(source);
        assert!(
            compilation.check().is_none(),
            "unsafe generic escape accepted: {source}"
        );
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "E-BORROW-RETURN"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn direct_reference_returns_are_checked_from_mir_in_both_declaration_orders() {
    let identity = "&'a i32 identity<'a>(&'a i32 value) { return value; }";
    let caller = "i32 f() { i32 value = 7; &i32 view = identity(&value); return *view; }";
    for source in [
        format!("{identity} {caller}"),
        format!("{caller} {identity}"),
    ] {
        established(&analyze(&source));
    }
}

#[test]
fn source_signature_regions_reject_an_unrelated_return_origin() {
    let report = analyze("&'a i32 wrong<'a,'b>(&'a i32 left, &'b i32 right) { return right; }");
    assert_eq!(report.functions[0].verdict, Verdict::Rejected);
    assert!(
        report.functions[0]
            .findings
            .iter()
            .any(|finding| finding.kind == FindingKind::RegionMismatch)
    );
}

#[test]
fn static_inputs_and_mutable_nested_regions_are_checked_independently_of_bodies() {
    let report = analyze(
        "void require_static(&'static i32 value) {} void f() { i32 value = 1; require_static(&value); }",
    );
    assert_eq!(
        report.functions[1].verdict,
        Verdict::Rejected,
        "{report:#?}"
    );
    established(&analyze(
        "&'a &'a i32 shrink<'a,'b>(&'a &'b i32 value) { return value; }",
    ));
    let report =
        analyze("&'a mut &'a i32 wrong<'a,'b>(&'a mut &'b i32 value) { return move value; }");
    assert_eq!(
        report.functions[0].verdict,
        Verdict::Rejected,
        "{report:#?}"
    );
}

#[test]
fn known_function_values_returned_by_factories_keep_their_call_summary() {
    let source = "type RefFn = for<'a> fn(&'a i32) -> &'a i32; &'a i32 identity<'a>(&'a i32 value) { return value; } RefFn factory() { return identity; } i32 f() { i32 value = 3; RefFn function = factory(); return *function(&value); }";
    established(&analyze(source));
}

#[test]
fn indirect_returns_and_stores_keep_fresh_reborrow_sites() {
    let declarations = "
        type RefFn = for<'a> fn(&'a mut i32) -> &'a mut i32;
        type Factory = fn() -> RefFn;
        &'a mut i32 reborrow<'a>(&'a mut i32 value) { return &mut *value; }
        &'a mut i32 forward<'a>(&'a mut i32 value) { return move value; }
    ";
    for (provider, select) in [
        (
            "RefFn factory() { return reborrow; } Factory make_factory() { return factory; }",
            "Factory make = make_factory(); RefFn saved = make();",
        ),
        (
            "void install(&mut RefFn destination) { *destination = reborrow; }",
            "RefFn saved = forward; install(&mut saved);",
        ),
    ] {
        let source = format!(
            "{declarations} {provider} i32 main() {{
                i32 value = 4;
                {select}
                auto view = saved(&mut value);
                *view = 5;
                return *view;
            }}"
        );
        established(&analyze(&source));
        let conflict = source.replace("return *view;", "value = 6; return *view;");
        let report = analyze(&conflict);
        assert!(
            report.functions.iter().any(|function| function
                .findings
                .iter()
                .any(|finding| finding.kind == FindingKind::Conflict)),
            "{report:#?}"
        );
    }
}

#[test]
fn spawn_result_summary_is_independent_of_mir_body_order() {
    use mir::borrow::summary::Origin;

    let source = "
        &'a mut i32 read_child<'a>(&'a mut i32 value) { return move value; }
        &'a mut i32 relay<'a>(&'a mut i32 first, &'a mut i32 second) {
            scope {
                match (spawn read_child(move first)) {
                    Result::Ok(task) => match (task.join()) {
                        Result::Ok(joined) => { return move joined; },
                        Result::Err(_) => {}
                    },
                    Result::Err(_) => {}
                };
            }
            return move second;
        }
        i32 main() {
            i32 first = 41; i32 second = 42;
            auto joined = relay(&mut first, &mut second);
            return *joined;
        }
    ";
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("spawn-order.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let (mut hir, mut program) = compilation.check_mir().unwrap();
    let parent = move_spawn_before_callee(&mut program, file);
    let report = mir::borrow::analyze(&program, &mut hir).unwrap();
    let summary = report
        .summaries
        .iter()
        .find(|f| f.definition == parent)
        .unwrap();
    let returned = &summary.normal.as_ref().unwrap().returned;
    assert!(summary.complete && !returned.unknown, "{summary:#?}");
    assert_eq!(
        returned.fields[&[][..]],
        [Origin::Input(0), Origin::Input(1)].into()
    );
}

fn move_spawn_before_callee(
    program: &mut mir::Program,
    file: cavo_compiler::source::FileId,
) -> hir::DefId {
    let (owner, callee) = program
        .functions
        .iter()
        .enumerate()
        .find_map(|(index, body)| {
            body.blocks.iter().find_map(|block| match block.terminator {
                mir::Terminator::Spawn {
                    callee: mir::Operand::Function { definition, .. },
                    ..
                } if block.span.file == file => Some((index, definition)),
                _ => None,
            })
        })
        .expect("direct spawn");
    program.functions.swap(0, owner);
    let target = program
        .functions
        .iter()
        .position(|body| body.definition == callee)
        .unwrap();
    let last = program.functions.len() - 1;
    program.functions.swap(target, last);
    program.functions[0].definition
}

#[test]
fn reference_stores_replace_origins_in_callers() {
    let source = "void put<'a>(&mut &'a i32 slot, &'a i32 next) { *slot = next; } i32 f() { i32 old = 1; i32 fresh = 2; &i32 slot = &old; put(&mut slot, &fresh); old = 3; return *slot; }";
    established(&analyze(source));
    let report = analyze(&source.replace("old = 3", "fresh = 3"));
    assert_eq!(
        report.functions[1].verdict,
        Verdict::Rejected,
        "{report:#?}"
    );
}

#[test]
fn nested_reads_and_swaps_use_one_entry_snapshot() {
    let source = "void swap<'a>(&mut &'a i32 left, &mut &'a i32 right) { &'a i32 saved = *left; *left = *right; *right = saved; } i32 f() { i32 a = 1; i32 b = 2; &i32 left = &a; &i32 right = &b; swap(&mut left, &mut right); return *left + *right; }";
    established(&analyze(source));
    let report = analyze(&source.replace("return *left + *right", "a = 5; return *right"));
    assert_eq!(
        report.functions[1].verdict,
        Verdict::Rejected,
        "{report:#?}"
    );
}

#[test]
fn recursive_components_reach_a_reference_summary_fixed_point() {
    let report = analyze(
        "&'a i32 walk<'a>(&'a i32 value, bool done) { if (done) { return value; } return walk(value, true); } i32 f() { i32 x = 1; return *walk(&x, false); }",
    );
    established(&report);
    assert!(
        report
            .summaries
            .iter()
            .all(|summary| summary.normal.is_some())
    );
}

#[test]
fn mutually_recursive_calls_propagate_a_late_reference_origin() {
    let definitions = r#"
        &'a i32 first<'a>(&'a i32 value, bool done) { return second(value, done); }
        &'a i32 second<'a>(&'a i32 value, bool done) { return third(value, done); }
        &'a i32 third<'a>(&'a i32 value, bool done) {
            if (done) { return value; }
            return first(value, true);
        }
    "#;
    let caller = "i32 use() { i32 x = 1; auto view = first(&x, false); return *view; }";
    established(&analyze(&format!("{definitions}{caller}")));

    let caller = caller.replace("return *view", "x = 5; return *view");
    let report = analyze(&format!("{definitions}{caller}"));
    assert!(
        report
            .functions
            .last()
            .unwrap()
            .findings
            .iter()
            .any(|finding| { finding.kind == FindingKind::Conflict }),
        "{report:#?}"
    );
}

#[test]
fn returned_reborrows_freeze_the_parent_until_the_childs_last_use() {
    let base = "&mut i32 child(&mut i32 value) { return &mut *value; } void f() { i32 x = 1; &mut i32 parent = &mut x; &mut i32 view = child(parent); *view = 2; *parent = 3; }";
    established(&analyze(base));
    let report = analyze(&base.replace("*view = 2; *parent = 3;", "*parent = 3; *view = 2;"));
    assert_eq!(
        report.functions[1].verdict,
        Verdict::Rejected,
        "{report:#?}"
    );
}

fn trusted(source: &str, returns: &str, stores: Option<&str>) -> (Compilation, hir::Program) {
    let mut compilation = parsed(source);
    let hir = compilation.check_types().unwrap();
    let declaration =
        external::interface::interfaces(&hir, &compilation.symbols, &compilation.sources)
            .unwrap()
            .remove(0);
    let (schema, writes, stores) = stores.map_or((1, "[]", String::new()), |stores| {
        (2, "[0]", format!(",\"stores\":{stores}"))
    });
    let document = format!(
        r#"{{"schema":{schema},"id":"mir","version":"1","artifact":"sha256:{}","functions":[{{"name":"{}","abi":"{}","signature":"{}","effects":{{"no_retain":true,"no_free":true,"no_callback":true,"no_unwind":true,"no_suspend":true,"no_block":true,"no_allocate":true,"preserves_validity":true,"reads":[0],"writes":{writes}{stores}}},"returns":[{returns}]}}]}}"#,
        "a".repeat(64),
        declaration.name,
        declaration.abi,
        declaration.signature
    );
    let digest = compilation
        .add_external_summary("mir.cavosum", document)
        .unwrap();
    compilation.trust_summary(digest);
    let hir = compilation
        .check()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    (compilation, hir)
}

#[test]
fn trusted_external_returns_keep_assumptions_through_source_wrappers() {
    let (compilation, mut hir) = trusted(
        "extern \"C\" { @effects(*) &'a i32 native<'a>(&'a i32 x); } &'a i32 wrap<'a>(&'a i32 x) { return native(x); } i32 f() { i32 x = 3; return *wrap(&x); }",
        "\"0\"",
        None,
    );
    let core = mir::lower(&mut hir).unwrap();
    let external = &compilation.local_analysis.as_ref().unwrap().summaries;
    let report = mir::borrow::analyze_with_summaries(&core, &mut hir, external).unwrap();
    assert!(report.functions.iter().all(|function| function.verdict == Verdict::Assumed && function.assumptions.len() == 1), "{report:#?}");
}

#[test]
fn normal_only_external_stores_do_not_claim_cancel_postconditions() {
    let (compilation, mut hir) = trusted(
        "extern \"C\" { @effects(*) void native<'a>(&mut &'a i32 slot, &'a i32 next); } i32 f() { i32 old = 1; i32 fresh = 2; &i32 slot = &old; native(&mut slot, &fresh); old = 3; return *slot; }",
        "",
        Some(r#"[{"target":"0.*","sources":["1"],"when":"always"}]"#),
    );
    let core = mir::lower(&mut hir).unwrap();
    let external = &compilation.local_analysis.as_ref().unwrap().summaries;
    let report = mir::borrow::analyze_with_summaries(&core, &mut hir, external).unwrap();
    assert_eq!(report.functions[0].verdict, Verdict::Unknown);
    assert!(
        report.functions[0]
            .gaps
            .iter()
            .any(|gap| gap.kind == GapKind::CallReferenceEffects)
    );
    assert_eq!(report.functions[0].assumptions.len(), 1);
}
