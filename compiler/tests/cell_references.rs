#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::{Optimization, Runtime};
use support::{Image, accepts, rejects};
const ALIASES: &str = r#"
import std::cell;import std::boxed;
@thread_bound i32 main(){
 i32 x=1;i32 y=42;auto c=cell::Cell::new(&x);auto a=&c;auto b=a;
 a.set(&y);x=3;if(*b.get()!=42){return 91;}
 auto old=b.replace(&x);if(*old!=42||*a.get()!=3){return 92;}
 auto owned=match(boxed::Box::new(cell::Cell::new(&x))){Result::Ok(v)=>move v,_=>{return 93;}};
 auto view=owned.get();view.set(&y);if(*view.get()!=42){return 94;}
 return 0;
}
"#;
#[test]
fn source_cell_reference_aliases_and_lifetime_failures() {
    accepts(ALIASES);
    rejects(
        r#"import std::cell; @thread_bound &i32 bad(){i32 x=1;i32 y=2;auto c=cell::Cell::new(&x);c.set(&y);return c.get();}i32 main(){return 0;}"#,
        "E-BORROW-RETURN",
    );
    rejects(
        r#"import std::cell; @thread_bound i32 main(){i32 x=1;auto c=cell::Cell::new(&x);{i32 local=2;c.set(&local);}return *c.get();}"#,
        "E-BORROW",
    );
    rejects(
        r#"import std::cell; @thread_bound i32 main(){i32 x=1;i32 y=2;auto c=cell::Cell::new(&x);auto old=c.replace(&y);x=3;return *old;}"#,
        "E-BORROW-CONFLICT",
    );
}
#[test]
fn native_reference_replacement_follows_aliases_and_unique_box() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for o in [Optimization::O0, Optimization::O2] {
            let image = Image::new();
            let built = if runtime == Runtime::Llam {
                image.build(ALIASES, o)
            } else {
                image.build_runtime(ALIASES, runtime, o)
            };
            if built {
                image.run();
            }
        }
    }
}
fn coverage_gap(text: &str) {
    let mut c = support::source(text);
    let mut p = c
        .check_executable()
        .unwrap_or_else(|| panic!("{}", support::diagnostic(&c)));
    let e = cavo_compiler::codegen::emit(&mut p, &c.symbols, "arm64-apple-darwin")
        .err()
        .expect("unmodeled shared/opaque Cell writes must not be approved");
    assert_eq!(e.code, "E-CODEGEN-COVERAGE", "{e:?}");
}
#[test]
fn shared_heap_and_abstract_calls_do_not_copy_handle_local_origins() {
    coverage_gap(
        r#"import std::cell;import std::sync;@thread_bound i32 main(){i32 x=1;i32 y=2;auto a=match(sync::Arc::new(cell::Cell::new(&x))){Result::Ok(v)=>move v,_=>{return 91;}};auto b=a.clone();a.get().set(&y);return *b.get().get();}"#,
    );
    coverage_gap(
        r#"import std::cell;@thread_bound @effects(write_memory) void change<'a>(&cell::Cell<&'a i32> c,&'a i32 x){c.set(x);} @thread_bound i32 main(){i32 x=1;i32 y=2;auto c=cell::Cell::new(&x);change(&c,&y);return *c.get();}"#,
    );
}
