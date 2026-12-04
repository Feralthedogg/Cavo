use super::*;

pub(super) fn fail_allocation_number(ir: String, failure: u32) -> String {
    let pattern = "call ptr @cavo_rt_allocate(";
    assert!(
        ir.contains(pattern),
        "must fault a real generated vector allocation"
    );
    let mut output = ir.replace(pattern, "call ptr @__cavo_test_vector_allocate(");
    output.push_str(&format!(
        r#"
@__cavo_test_vector_allocations = internal global i32 0, align 4
define internal ptr @__cavo_test_vector_allocate(i64 %count, i64 %size, i64 %alignment) {{
entry:
  %old = load atomic i32, ptr @__cavo_test_vector_allocations monotonic, align 4
  %next = add i32 %old, 1
  store atomic i32 %next, ptr @__cavo_test_vector_allocations monotonic, align 4
  %fail = icmp eq i32 %next, {failure}
  br i1 %fail, label %failed, label %allocate
failed:
  ret ptr null
allocate:
  %value = call ptr @cavo_rt_allocate(i64 %count, i64 %size, i64 %alignment)
  ret ptr %value
}}
"#
    ));
    output
}

#[test]
fn initial_vector_capacity_failure_acquires_nothing() {
    let source = "i32 main() { auto r = Vec::<i32>::with_capacity(8); return match (move r) { Result::Ok(v) => if (v.len() == 0 && v.capacity() >= 8) { 52 } else { 90 }, Result::Err(_) => 51 }; }";
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| fail_allocation_number(ir, 1), 51);
        image.run(source, |ir| ir, 52);
    }
}

const FAILED_PUSH: &str = r#"
    struct Note<'a> { i32 id; &'a mut i32 drops; }
    impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.drops += 1; } }
    i32 main() {
        i32 drops = 0;
        i32 code = 80;
        {
            Vec<Note> values = Vec::new();
            auto result = values.push(Note { id: 43, drops: &mut drops });
            match (move result) {
                Result::Ok(_) => {},
                Result::Err(failure) => {
                    if (values.len() != 0) { return 91; }
                    if (failure.value.id != 43) { return 92; }
                    code = 43;
                }
            };
        }
        return if (drops == 1) { code + 1 } else { 93 };
    }
"#;

#[test]
fn failed_vector_push_returns_the_original_noncopy_owner() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(FAILED_PUSH, |ir| fail_allocation_number(ir, 1), 44);
        image.run(FAILED_PUSH, |ir| ir, 81);
    }
}

const FAILED_GROWTH: &str = r#"
    struct Parcel { i32 id; }
    i32 main() {
        Vec<Parcel> values = Vec::new();
        match (values.reserve(1)) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        while (values.len() < values.capacity()) {
            match (values.push(Parcel { id: 11 })) { Result::Ok(_) => {}, Result::Err(_) => { return 92; } };
        }
        usize before = values.len();
        auto result = values.push(Parcel { id: 42 });
        match (move result) {
            Result::Ok(_) => { return 93; },
            Result::Err(failure) => { if (failure.value.id != 42) { return 94; } }
        };
        if (values.len() != before || values.capacity() != before) { return 95; }
        for (usize i = 0; i < before; i += 1) {
            match (values.get(i)) { Option::Some(value) => { if (value.id != 11) { return 96; } }, Option::None => { return 97; } };
        }
        return 51;
    }
"#;

#[test]
fn failed_vector_growth_keeps_the_existing_prefix_and_returned_value() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(FAILED_GROWTH, |ir| fail_allocation_number(ir, 2), 51);
    }
}

const FAILED_RESERVE: &str = r#"
    struct Note<'a> { i32 id; &'a mut i32 drops; }
    impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.drops += 1; } }
    i32 main() {
        i32 drops = 0;
        i32 code = 80;
        {
            Vec<Note> values = Vec::new();
            values.push(Note { id: 42, drops: &mut drops });
            usize capacity = values.capacity();
            match (values.reserve(capacity + 1)) {
                Result::Ok(_) => {},
                Result::Err(_) => {
                    if (values.len() != 1 || values.capacity() != capacity) { return 91; }
                    match (values.get(0)) { Option::Some(value) => { if (value.id != 42) { return 93; } code = 50; }, Option::None => { return 92; } };
                }
            };
        }
        return if (drops == 1) { code + 1 } else { 94 };
    }
"#;

#[test]
fn failed_reserve_does_not_drop_or_replace_the_existing_owner() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(FAILED_RESERVE, |ir| fail_allocation_number(ir, 2), 51);
        image.run(FAILED_RESERVE, |ir| ir, 81);
    }
}

#[test]
fn cancelled_child_drops_its_vector_prefix_and_allocation() {
    let source = format!(
        r#"{OWNER}
        void spin<'a>(Vec<Note<'a>> values) {{ while (true) {{}} }}
        i32 main() {{
            i32 drops = 0; i32 code = 80;
            {{
                Vec<Note> values = Vec::new();
                values.push(Note {{ count: &mut drops }});
                scope {{
                    auto admission = spawn spin(move values);
                    match (move admission) {{
                        Result::Ok(task) => {{
                            task.cancel();
                            match (task.join()) {{ Result::Err(task::TaskError::Cancelled) => {{ code = 50; }}, _ => {{}} }};
                        }}, Result::Err(_) => {{}}
                    }};
                }}
            }}
            return if (drops == 1) {{ code + 1 }} else {{ 95 }};
        }}"#
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, |ir| ir, 51);
    }
}

#[test]
fn scope_drain_destroys_an_unobserved_vector_result() {
    let source = format!(
        r#"{OWNER}
        Vec<Note<'a>> produce<'a>(Note<'a> note, &mut i32 finished) {{
            Vec<Note<'a>> values = Vec::new();
            values.push(move note);
            *finished = 7;
            return move values;
        }}
        i32 main() {{
            i32 drops = 0; i32 finished = 0;
            scope {{
                auto admission = spawn produce(Note {{ count: &mut drops }}, &mut finished);
                match (move admission) {{ Result::Ok(_) => {{}}, Result::Err(_) => {{ return 91; }} }};
            }}
            return if (drops == 1 && finished == 7) {{ 51 }} else {{ 92 }};
        }}"#
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, |ir| ir, 51);
    }
}
