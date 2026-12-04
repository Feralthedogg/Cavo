use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

fn compilation(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("cell.cavo", source.into()).unwrap();
    compilation.parse(file);
    compilation
}

fn diagnostics(compilation: &Compilation) -> String {
    compilation
        .diagnostics
        .iter()
        .map(|d| d.render(&compilation.sources))
        .collect()
}

fn accepts(source: &str) {
    let mut compilation = compilation(source);
    assert!(
        compilation.check_executable().is_some(),
        "{source}\n{}",
        diagnostics(&compilation)
    );
}

fn rejects(source: &str, code: &str) {
    let mut compilation = compilation(source);
    assert!(compilation.check_executable().is_none(), "{source}");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code.starts_with(code)),
        "{source}\n{}",
        diagnostics(&compilation)
    );
}

struct Image(PathBuf);
impl Image {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target");
        let path = root.join(format!(
            "cell-native-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn execute(&self, source: &str, options: &Options) -> String {
        let mut compilation = compilation(source);
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{}", diagnostics(&compilation)));
        let output = self.0.join("program");
        native::build(
            &mut program,
            &compilation.symbols,
            options,
            OutputKind::Executable,
            &output,
        )
        .unwrap_or_else(|e| panic!("{e:#?}"));
        let stdout = self.0.join("stdout");
        let capture = fs::File::create(&stdout).unwrap();
        let mut child = Command::new(output)
            .stdout(Stdio::from(capture))
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(20);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert_eq!(status.code(), Some(0));
                return fs::read_to_string(stdout).unwrap();
            }
            if Instant::now() >= deadline {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("cell program did not terminate");
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}
impl Drop for Image {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn options(runtime: Runtime, optimization: Optimization) -> Option<Options> {
    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|p| p.join("llc").is_file())
        });
    let sdk = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target/cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY)
        });
    if llvm.is_none() || runtime == Runtime::Llam && !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "cell tests require LLVM and qualified SDK"
        );
        return None;
    }
    Some(Options {
        llvm_bin: llvm,
        llam_sdk: Some(sdk),
        runtime,
        optimization,
        ..Options::default()
    })
}

#[test]
fn cell_source_api_and_origin_views() {
    accepts(
        "import std::cell; i32 main() { auto c=cell::Cell::new(3); c.set(4); i32 old=c.replace(5); return c.into_inner()-old-1; }",
    );
    accepts(
        "import std::cell; i32 main() { i32 x=42; auto c=cell::Cell::new(&x); auto r=c.get(); return *r-42; }",
    );
    rejects(
        "impl<T: Copy> Copy for std::cell::Cell<T> {} i32 main() {return 0;}",
        "E-COPY",
    );
    rejects(
        "impl<T: Copy> Drop for std::cell::Cell<T> {void drop(&mut self) {}} i32 main(){return 0;}",
        "E-CELL-DROP",
    );
    rejects(
        "i32 main() { std::cell::Cell<i32> c=std::cell::Cell {value:1}; return 0;}",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "&'static i32 bad() { i32 x=42; auto c=std::cell::Cell::new(&x); return c.get(); } i32 main() {return 0;}",
        "E-BORROW",
    );
}

#[test]
fn cell_shared_transfer_is_rejected() {
    rejects(
        "import std::cell; void child(&cell::Cell<i32> c) {c.get();} i32 main() {auto c=cell::Cell::new(0); scope {auto t=spawn child(&c);} return 0;}",
        "E-TASK-TRANSFER",
    );
}

const API: &str = r#"
import std::cell;
struct Pair {i32 x; i32 y;}
impl Copy for Pair {}
@thread_bound i32 main() {
    auto c=cell::Cell::new(7);
    auto a=&c; auto b=&c;
    a.set(9); if (b.get()!=9 || a.replace(11)!=9 || b.get()!=11) {return 21;}
    i32 desired=20; desired=c.replace(move desired);
    if (desired!=11 || c.get()!=20) {return 25;} c.set(11);
    auto zero=cell::Cell::new(()); zero.set(()); zero.replace(()); zero.into_inner();
    auto p=cell::Cell::new(Pair {x:20,y:22});
    auto before=p.get(); p.set(Pair {x:1,y:2});
    if (before.x+before.y!=42 || p.get().x!=1) {return 22;}
    auto xs=cell::Cell::new([1,2,3]); auto ys=xs.replace([4,5,6]);
    if (ys[0]!=1 || xs.get()[2]!=6) {return 23;}
    i32 x=42; auto view=cell::Cell::new(&x);
    if (*view.get()!=42 || *view.into_inner()!=42) {return 24;}
    std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
    return c.into_inner()-11;
}
"#;

#[test]
fn native_cell_snapshots_and_private_mutation_in_affine_frame() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            if let Some(options) = options(runtime, optimization) {
                Image::new().execute(API, &options);
            }
        }
    }
}

#[test]
fn local_reference_replacement_retains_the_new_origin() {
    let mut c = compilation(
        "import std::cell; @thread_bound i32 main(){i32 x=1;i32 y=2;auto c=cell::Cell::new(&x);c.set(&y);return *c.get()-2;}",
    );
    let program = c
        .check_executable()
        .unwrap_or_else(|| panic!("{}", diagnostics(&c)));
    let main = program
        .hir
        .definitions
        .iter()
        .position(|d| c.symbols.get(d.name) == "main")
        .unwrap();
    let report = c
        .mir_analysis
        .as_ref()
        .unwrap()
        .borrows
        .functions
        .iter()
        .find(|f| f.definition.0 as usize == main)
        .unwrap();
    assert!(report.gaps.is_empty(), "{report:?}");
}

#[test]
fn custom_cell_provider_cannot_expose_or_construct_physical_fields() {
    let provider = "@lang(copy) trait Copy {} @lang(shared_cell) struct C<T: Copy> { T value; } ";
    for (body, code) in [
        (
            "&'a i32 reveal<'a>(&'a C<i32> c) { return &c.value; }",
            "E-CELL-STORAGE",
        ),
        (
            "C<i32> create() { return C {value:1}; }",
            "E-OWNED-CONSTRUCT",
        ),
        (
            "i32 reveal(C<i32> c) { return match (move c) { C {value: v} => v }; }",
            "E-CELL-STORAGE",
        ),
    ] {
        let mut c = Compilation::default();
        let file = c
            .sources
            .add(
                "provider.cavo",
                format!("{provider} {body} i32 main() {{return 0;}}"),
            )
            .unwrap();
        c.parse(file);
        assert!(c.check_executable().is_none());
        assert!(
            c.diagnostics.iter().any(|d| d.code == code),
            "{}",
            diagnostics(&c)
        );
    }
}
