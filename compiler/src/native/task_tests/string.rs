use super::vector::fail_allocation_number;
use super::*;

const FAILED_APPEND: &str = r#"
    i32 main() {
        String text = match (String::from_str("가")) {
            Result::Ok(value) => move value, Result::Err(_) => { return 90; }
        };
        usize capacity = text.capacity();
        match (text.push_str("🦊 longer than spare capacity")) {
            Result::Ok(_) => { return 80; }, Result::Err(_) => {}
        };
        return if (text.len() == 3 && text.capacity() == capacity && text.as_str().eq("가")) { 51 } else { 91 };
    }
"#;

#[test]
fn failed_string_growth_keeps_the_original_valid_prefix_and_allocation() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for operation in [
            "text.push_str(\"🦊 longer than spare capacity\")",
            "text.push('🦊')",
            "text.reserve(4096)",
            "text.try_clone()",
        ] {
            let source = FAILED_APPEND.replace(
                "text.push_str(\"🦊 longer than spare capacity\")",
                operation,
            );
            image.run(&source, |ir| fail_allocation_number(ir, 2), 51);
            image.run(&source, |ir| ir, 80);
        }
    }
}

#[test]
fn failed_initial_string_allocation_returns_an_error_without_resources() {
    let source = "i32 main() { return match (String::from_str(\"가🦊\")) { Result::Ok(_) => 80, Result::Err(_) => 51 }; }";
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| fail_allocation_number(ir, 1), 51);
        image.run(source, |ir| ir, 80);
    }
}

#[test]
fn failed_owned_formatting_releases_the_partial_output() {
    let source = r#"i32 main() {
        return match (std::fmt::format(f"prefix {'🦊'} {42}")) {
            Result::Err(std::string::FormatError::Allocation(_)) => 51,
            Result::Ok(_) => 80, _ => 91
        };
    }"#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for failure in [1, 2] {
            image.run(source, |ir| fail_allocation_number(ir, failure), 51);
        }
        image.run(source, |ir| ir, 80);
    }
}

#[test]
fn cancelled_child_releases_its_string_and_byte_storage() {
    let source = r#"
        void spin(String text) { while (true) { auto view = text.as_str(); } }
        i32 main() {
            i32 code = 80;
            String text = match (String::from_str("가🦊")) { Result::Ok(value) => move value, _ => { return 91; } };
            scope {
                auto admission = spawn spin(move text);
                match (move admission) {
                    Result::Ok(task) => {
                        task.cancel();
                        match (task.join()) { Result::Err(task::TaskError::Cancelled) => { code = 51; }, _ => {} };
                    }, Result::Err(_) => { return 92; }
                };
            }
            return code;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| ir, 51);
    }
}

#[test]
fn drain_releases_an_unobserved_owned_string_result() {
    let source = r#"
        Result<String, AllocError> produce(&mut i32 finished) {
            String text = String::from_str("가🦊")?;
            *finished = 7;
            return Result::Ok(move text);
        }
        i32 main() {
            i32 finished = 0;
            scope {
                auto admission = spawn produce(&mut finished);
                match (move admission) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
            }
            return if (finished == 7) { 51 } else { 92 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| ir, 51);
    }
}
