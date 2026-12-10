#[path = "support/pattern_machine.rs"]
mod pattern_machine;

use cavo_compiler::{Compilation, mir};
use pattern_machine::{Machine, Value, checked, definition};

fn rejected(source: &str, code: &str) {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("bad-pattern.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == code),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn boolean_and_scalar_patterns_select_only_the_matching_arm() {
    let (compilation, hir, mir) = checked(
        "i32 flag(bool value) { return match (value) { true => 11, false => 22 }; } i32 number(i32 value) { return match (value) { 0 => 30, 7 => 40, _ => 50 }; }",
    );
    for (input, expected) in [(true, 11), (false, 22)] {
        let mut machine = Machine::new(
            &compilation,
            &hir,
            &mir,
            "flag",
            vec![("value", Value::Bool(input))],
        );
        assert_eq!(machine.run(), Value::Integer(expected));
    }
    for (input, expected) in [(0, 30), (7, 40), (8, 50)] {
        let mut machine = Machine::new(
            &compilation,
            &hir,
            &mir,
            "number",
            vec![("value", Value::Integer(input))],
        );
        assert_eq!(machine.run(), Value::Integer(expected));
    }
}

#[test]
fn constant_patterns_match_values_and_cover_constant_ranges() {
    let (compilation, hir, mir) = checked(
        "const u8 A = 1; const u8 B = A + 1;\n\
         i32 choose(u8 x) { return match (x) { A => 10, B => 20, _ => 30 }; }\n\
         i32 classify(u8 x) {\n\
             const u8 begin = B + 1;\n\
             return match (x) { 0 | A | B => 40, begin..=u8::MAX => 50 };\n\
         }",
    );
    for value in 0..=255 {
        let run = |name| {
            Machine::new(
                &compilation,
                &hir,
                &mir,
                name,
                vec![("x", Value::Integer(value))],
            )
            .run()
        };
        assert_eq!(
            run("choose"),
            Value::Integer(match value {
                1 => 10,
                2 => 20,
                _ => 30,
            }),
        );
        assert_eq!(
            run("classify"),
            Value::Integer(if value <= 2 { 40 } else { 50 }),
        );
    }
}

#[test]
fn constant_patterns_respect_scope_and_record_shorthand() {
    let (compilation, hir, mir) = checked(
        "const bool ready = false;\n\
         struct Flags { bool ready; bool armed; }\n\
         i32 f(Flags x) {\n\
             const bool ready = true;\n\
             return match (x) { Flags { ready, armed: ready } => 1,\n\
                                Flags { ready, armed: false } if (ready) => 2,\n\
                                _ => 3 };\n\
         }",
    );
    for (ready, armed, result) in [(false, true, 1), (true, false, 2), (false, false, 3)] {
        let flags = Value::Fields(vec![Some(Value::Bool(ready)), Some(Value::Bool(armed))]);
        let mut machine = Machine::new(&compilation, &hir, &mir, "f", vec![("x", flags)]);
        assert_eq!(machine.run(), Value::Integer(result));
    }
}

#[test]
fn invalid_constants_are_rejected_instead_of_binding() {
    rejected(
        "const u8 A = 1; i32 f(u8 x) { return match (x) { A => 10 }; }",
        "E-MATCH-EXHAUSTIVE",
    );
    rejected(
        "const i32 A = 1; i32 f(u8 x) { return match (x) { A => 10, _ => 20 }; }",
        "E-TYPE-MISMATCH",
    );
    rejected(
        "i32 f(u8 x) { const u8 KEY = x; return match (x) { KEY => 10, _ => 20 }; }",
        "E-MATCH-PATTERN",
    );
}

#[test]
fn nested_positional_patterns_cover_the_actual_payload_product() {
    let (compilation, hir, mir) = checked(
        "enum Inner { Flag(bool), Empty } enum Outer { Wrap(Inner), Other } i32 f(Outer value) { return match (value) { Outer::Wrap(Inner::Flag(true)) => 1, Outer::Wrap(Inner::Flag(false)) => 2, Outer::Wrap(Inner::Empty) => 3, Outer::Other => 4 }; }",
    );
    let wrap = definition(&compilation, &hir, "Wrap");
    let flag = definition(&compilation, &hir, "Flag");
    let empty = definition(&compilation, &hir, "Empty");
    let other = definition(&compilation, &hir, "Other");
    let cases = [
        (
            Value::Variant(
                wrap,
                vec![Some(Value::Variant(flag, vec![Some(Value::Bool(true))]))],
            ),
            1,
        ),
        (
            Value::Variant(
                wrap,
                vec![Some(Value::Variant(flag, vec![Some(Value::Bool(false))]))],
            ),
            2,
        ),
        (
            Value::Variant(wrap, vec![Some(Value::Variant(empty, vec![]))]),
            3,
        ),
        (Value::Variant(other, vec![]), 4),
    ];
    for (value, expected) in cases {
        let mut machine = Machine::new(&compilation, &hir, &mir, "f", vec![("value", value)]);
        assert_eq!(machine.run(), Value::Integer(expected));
    }
}

#[test]
fn a_false_guard_does_not_move_the_candidate_payload() {
    let (compilation, hir, mir) = checked(
        "enum Packet<T> { Item(T), Empty } bool refuse<T>(&T value) { return false; } T f<T>(Packet<T> packet, T fallback) { return match (move packet) { Packet::Item(payload) if (refuse(&payload)) => move payload, Packet::Item(payload) => move payload, Packet::Empty => move fallback }; }",
    );
    let item = definition(&compilation, &hir, "Item");
    let input = Value::Variant(item, vec![Some(Value::Owned("payload"))]);
    let mut machine = Machine::new(
        &compilation,
        &hir,
        &mir,
        "f",
        vec![("packet", input), ("fallback", Value::Owned("fallback"))],
    );
    machine.stub("refuse", Value::Bool(false));
    assert_eq!(machine.run(), Value::Owned("payload"));
    let guard = machine
        .events
        .iter()
        .position(|event| event == "call:refuse")
        .unwrap();
    let moved = machine
        .events
        .iter()
        .position(|event| event == "move-leaf:payload")
        .unwrap();
    assert!(guard < moved, "{:#?}", machine.events);
    assert_eq!(
        machine
            .events
            .iter()
            .filter(|event| event.as_str() == "drop:fallback")
            .count(),
        1
    );
    assert!(!machine.events.iter().any(|event| event == "drop:payload"));
}

#[test]
fn borrowed_patterns_produce_references_to_the_original_payload() {
    let (compilation, hir, mir) = checked(
        "enum Choice { Value(i32), Empty } i32 f() { Choice choice = Choice::Value(17); return match (choice) { Choice::Value(ref value) => *value, Choice::Empty => 0 }; }",
    );
    let mut machine = Machine::new(&compilation, &hir, &mir, "f", vec![]);
    assert_eq!(machine.run(), Value::Integer(17));
}

#[test]
fn block_arms_return_through_the_enclosing_cleanup() {
    let (compilation, hir, mir) = checked(
        "void mark() {} i32 f(bool value) { defer { mark(); } match (value) { true => { return 7; }, false => { return 9; } }; }",
    );
    for (value, expected) in [(true, 7), (false, 9)] {
        let mut machine = Machine::new(
            &compilation,
            &hir,
            &mir,
            "f",
            vec![("value", Value::Bool(value))],
        );
        assert_eq!(machine.run(), Value::Integer(expected));
        assert_eq!(
            machine
                .events
                .iter()
                .filter(|event| event.as_str() == "call:mark")
                .count(),
            1
        );
    }
}

#[test]
fn guarded_rows_do_not_establish_exhaustiveness() {
    rejected(
        "i32 f(bool value) { return match (value) { true if (value) => 1, false => 0 }; }",
        "E-MATCH-EXHAUSTIVE",
    );
    rejected(
        "enum Inner { Flag(bool), Empty } enum Outer { Wrap(Inner), Other } i32 f(Outer value) { return match (value) { Outer::Wrap(Inner::Flag(true)) => 1, Outer::Wrap(Inner::Empty) => 2, Outer::Other => 3 }; }",
        "E-MATCH-EXHAUSTIVE",
    );
}

#[test]
fn guards_cannot_consume_uncommitted_non_copy_bindings() {
    rejected(
        "enum Packet<T> { Item(T), Empty } bool consume<T>(T value) { return true; } T f<T>(Packet<T> packet, T fallback) { return match (move packet) { Packet::Item(payload) if (consume(move payload)) => move fallback, _ => move fallback }; }",
        "E-MATCH-GUARD-MOVE",
    );
}

#[test]
fn owned_non_copy_subjects_require_explicit_transfer() {
    rejected(
        "enum Packet<T> { Item(T), Empty } void f<T>(Packet<T> packet) { match (packet) { Packet::Item(payload) => {}, Packet::Empty => {} }; }",
        "E-MATCH-MOVE",
    );
}

#[test]
fn patterns_reject_wrong_variant_arity_and_wrong_enum_identity() {
    rejected(
        "enum Choice { Value(i32), Empty } i32 f(Choice choice) { return match (choice) { Choice::Value(a, b) => a, Choice::Empty => 0 }; }",
        "E-MATCH-ARITY",
    );
    rejected(
        "enum A { One } enum B { Two } i32 f(A value) { return match (value) { B::Two => 1, _ => 2 }; }",
        "E-MATCH-VARIANT",
    );
}

#[test]
fn verifier_rejects_payload_access_after_removing_the_tag_test() {
    let (_, mut hir, mut mir) = checked(
        "enum Choice { Value(i32), Empty } i32 f(Choice value) { return match (value) { Choice::Value(payload) => payload, Choice::Empty => 0 }; }",
    );
    let body = &mut mir.functions[0];
    let block = body
        .blocks
        .iter_mut()
        .find(|block| {
            block.statements.iter().any(|statement| {
                matches!(
                    statement.kind,
                    mir::StatementKind::Assign {
                        value: mir::Rvalue::IsVariant { .. },
                        ..
                    }
                )
            })
        })
        .expect("tag test");
    let mir::Terminator::Switch { yes, .. } = block.terminator else {
        panic!("tag test switch");
    };
    block.statements.retain(|statement| {
        !matches!(
            statement.kind,
            mir::StatementKind::Assign {
                value: mir::Rvalue::IsVariant { .. },
                ..
            }
        )
    });
    block.terminator = mir::Terminator::Goto(yes);
    assert!(mir.validate(&mut hir).is_err());
}

#[test]
fn integer_and_char_range_interval_splitting_establishes_exhaustiveness() {
    checked("i32 full_u8(u8 v) { return match (v) { 0..=255 => 1 }; }");
    checked("i32 split_u8(u8 v) { return match (v) { 0..100 => 1, 100 => 2, 101..=255 => 3 }; }");
    checked("i32 overlap_u8(u8 v) { return match (v) { 0..=150 => 1, 100..=255 => 2 }; }");
    checked("i32 full_i8(i8 v) { return match (v) { -128..=-1 => 1, 0 => 2, 1..=127 => 3 }; }");
    checked("i32 full_char(char c) { return match (c) { '\\u{0}'..='\\u{10FFFF}' => 1 }; }");
    checked(
        "i32 split_char(char c) { return match (c) { '\\u{0}'..='\\u{D7FF}' => 1, '\\u{E000}'..='\\u{10FFFF}' => 2 }; }",
    );
    checked(
        "i32 full_u128(u128 v) { return match (v) { 0..=340282366920938463463374607431768211455 => 1 }; }",
    );
    checked(
        "enum Wrap { Byte(u8), None } i32 nested(Wrap w) { return match (w) { Wrap::Byte(0..=127) => 1, Wrap::Byte(128..=255) => 2, Wrap::None => 3 }; }",
    );
}

#[test]
fn incomplete_integer_and_char_matches_report_concrete_missing_ranges() {
    let mut c = Compilation::default();
    let file = c
        .sources
        .add(
            "missing-u8.cavo",
            "i32 f(u8 v) { return match (v) { 0..=9 => 1, 11..=254 => 2 }; }".into(),
        )
        .unwrap();
    c.parse(file);
    assert!(c.check_mir().is_none());
    let diagnostic = c
        .diagnostics
        .iter()
        .find(|d| d.code == "E-MATCH-EXHAUSTIVE")
        .expect("missing u8 diagnostic");
    assert!(
        diagnostic
            .notes
            .iter()
            .any(|note| note.contains("10") && note.contains("255")),
        "{diagnostic:#?}"
    );

    let mut c = Compilation::default();
    let file = c
        .sources
        .add(
            "missing-range.cavo",
            "i32 f(u8 v) { return match (v) { 0..=127 => 1 }; }".into(),
        )
        .unwrap();
    c.parse(file);
    assert!(c.check_mir().is_none());
    let diagnostic = c
        .diagnostics
        .iter()
        .find(|d| d.code == "E-MATCH-EXHAUSTIVE")
        .expect("missing range diagnostic");
    assert!(
        diagnostic
            .notes
            .iter()
            .any(|note| note.contains("128..=255")),
        "{diagnostic:#?}"
    );

    rejected(
        "i32 f(u8 v) { return match (v) { 0..=255 if (v > 0) => 1 }; }",
        "E-MATCH-EXHAUSTIVE",
    );
}

#[test]
fn twelve_field_or_patterns_avoid_cartesian_explosion_in_coverage_and_lowering() {
    let (compilation, hir, mir) = checked(
        "struct Twelve { u8 f0; u8 f1; u8 f2; u8 f3; u8 f4; u8 f5; u8 f6; u8 f7; u8 f8; u8 f9; u8 f10; u8 f11; } \
         i32 classify(Twelve s) { \
             return match (s) { \
                 Twelve { f0: 0 | 1, f1: 0 | 1, f2: 0 | 1, f3: 0 | 1, f4: 0 | 1, f5: 0 | 1, \
                          f6: 0 | 1, f7: 0 | 1, f8: 0 | 1, f9: 0 | 1, f10: 0 | 1, f11: 0 | 1 } => 1, \
                 _ => 2 \
             }; \
         }",
    );
    let hit = Value::Fields(vec![Some(Value::Integer(1)); 12]);
    let mut miss_fields = vec![Some(Value::Integer(1)); 12];
    miss_fields[11] = Some(Value::Integer(2));
    let miss = Value::Fields(miss_fields);
    for (input, expected) in [(hit, 1), (miss, 2)] {
        let mut machine = Machine::new(&compilation, &hir, &mir, "classify", vec![("s", input)]);
        assert_eq!(machine.run(), Value::Integer(expected));
    }
    // Exhaustive 12-field bool OR without wildcard must also finish without E-MATCH-LIMIT.
    checked(
        "struct Flags { bool f0; bool f1; bool f2; bool f3; bool f4; bool f5; bool f6; bool f7; bool f8; bool f9; bool f10; bool f11; } \
         i32 all(Flags s) { \
             return match (s) { \
                 Flags { f0: false | true, f1: false | true, f2: false | true, f3: false | true, \
                         f4: false | true, f5: false | true, f6: false | true, f7: false | true, \
                         f8: false | true, f9: false | true, f10: false | true, f11: false | true } => 1 \
             }; \
         }",
    );
}
