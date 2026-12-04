#[path = "support/sync_native.rs"]
mod support;

use cavo_compiler::native::{Optimization, Runtime};
use support::{Image, accepts, rejects};

const CELL_BRANCHES: &str = r#"
import std::cell;
@thread_bound i32 probe(bool branch) {
    i32 x = 1; i32 y = 42;
    auto c = cell::Cell::new(&x); auto alias = &c;
    if (branch) { c.set(&y); } else { alias.set(&y); }
    x = 7;
    return *alias.get() - 42;
}
@thread_bound i32 main() { return probe(true) + probe(false); }
"#;

#[test]
fn all_incoming_paths_must_release_the_old_cell_origin() {
    accepts(CELL_BRANCHES);
    for conditional in [
        "if (branch) { c.set(&y); }",
        "while (branch) { c.set(&y); break; }",
    ] {
        let text = CELL_BRANCHES.replace(
            "if (branch) { c.set(&y); } else { alias.set(&y); }",
            conditional,
        );
        rejects(&text, "E-BORROW-CONFLICT");
    }
}

#[test]
fn old_cell_snapshots_keep_their_own_origin_after_branch_updates() {
    let text = CELL_BRANCHES
        .replace("auto alias = &c;", "auto alias = &c; auto old = c.get();")
        .replace("return *alias.get() - 42;", "return *old;");
    rejects(&text, "E-BORROW-CONFLICT");
}

#[test]
fn cell_branch_values_agree_in_both_runtimes_and_optimization_levels() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let image = Image::new();
            let built = if runtime == Runtime::Llam {
                image.build(CELL_BRANCHES, optimization)
            } else {
                image.build_runtime(CELL_BRANCHES, runtime, optimization)
            };
            if built {
                image.run();
            }
        }
    }
}

#[test]
fn acyclic_call_summary_results_do_not_depend_on_declaration_order() {
    use std::fmt::Write;
    for reverse in [false, true] {
        let mut text = "i32 main() { return step0(42) - 42; }".to_owned();
        for index in 0..128 {
            let index = if reverse { 127 - index } else { index };
            if index == 127 {
                write!(text, "i32 step{index}(i32 x) {{ return x; }}").unwrap();
            } else {
                write!(
                    text,
                    "i32 step{index}(i32 x) {{ return step{}(x); }}",
                    index + 1
                )
                .unwrap();
            }
        }
        accepts(&text);
    }
}
