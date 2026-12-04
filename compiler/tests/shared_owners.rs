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
    let file = compilation
        .sources
        .add("shared.cavo", source.into())
        .unwrap();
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
            "shared-native-{}-{}",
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
                panic!("shared program did not terminate");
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
            "shared tests require LLVM and qualified SDK"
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
fn shared_permissions_and_local_origins() {
    accepts(
        "i32 main() { match (std::sync::Arc::new(42)) { Result::Ok(a)=>{auto b=a.clone(); return *b.get()-42;},Result::Err(_)=>{return 1;} }; return 2; }",
    );
    rejects(
        "impl<T> Copy for std::sync::Arc<T> {} i32 main(){return 0;}",
        "E-COPY",
    );
    rejects(
        "impl<T> Copy for std::sync::Weak<T> {} i32 main(){return 0;}",
        "E-COPY",
    );
    rejects(
        "impl<T> Drop for std::sync::Arc<T> {void drop(&mut self){}} i32 main(){return 0;}",
        "E-SHARED-DROP",
    );
    rejects(
        "i32 main(){std::sync::Arc<i32> a=std::sync::Arc {};return 0;}",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "Result<std::sync::Arc<&'a i32>,AllocError> bad<'a>(){i32 x=1;return match(std::sync::Arc::new(&x)){Result::Ok(a)=>Result::Ok(a.clone()),Result::Err(_)=>Result::Err(AllocError {})};} i32 main(){return 0;}",
        "E-BORROW",
    );
    rejects(
        "void child(std::sync::Arc<std::cell::Cell<i32>> c) {} i32 main(){match(std::sync::Arc::new(std::cell::Cell::new(1))){Result::Ok(a)=>{scope {auto t=spawn child(move a);}},Result::Err(_)=>{}};return 0;}",
        "E-TASK-TRANSFER",
    );
}

#[test]
fn shared_identity_cannot_also_grant_box_extraction() {
    let mut c = Compilation::default();
    let f = c
        .sources
        .add(
            "roles.cavo",
            "@lang(owned_storage) @lang(shared_owner) struct A<T> {} i32 main(){return 0;}".into(),
        )
        .unwrap();
    c.parse(f);
    assert!(c.check_executable().is_none());
    assert!(
        c.diagnostics.iter().any(|d| d.code == "E-LANG-SHARED"),
        "{}",
        diagnostics(&c)
    );
}

const LIFECYCLE: &str = r#"
import std::sync;
import std::sync::atomic;
struct Watch<'a> { &'a atomic::Atomic<i32> drops; }
impl<'a> Drop for Watch<'a> {
    @effects(write_memory) @bounded
    void drop(&mut self) { self.drops.fetch_add(1,atomic::Ordering::SeqCst); }
}
i32 main() {
    auto drops=atomic::Atomic::new(0);
    auto weak=match (sync::Arc::new(Watch {drops:&drops})) {
        Result::Ok(a)=>{
            auto b=a.clone(); auto w=a.downgrade(); auto w2=w.clone();
            match(w2.upgrade()) {Option::Some(c)=>{if(c.get().drops.load(atomic::Ordering::SeqCst)!=0){return 11;}},Option::None=>{return 12;}};
            if(drops.load(atomic::Ordering::SeqCst)!=0){return 13;}
            move w
        },
        Result::Err(_)=>{return 14;}
    };
    if(drops.load(atomic::Ordering::SeqCst)!=1){return 15;}
    match(weak.upgrade()){Option::Some(_)=>{return 16;},Option::None=>{}};
    auto w2=weak.clone();
    match(w2.upgrade()){Option::Some(_)=>{return 17;},Option::None=>{}};
    return 0;
}
"#;

#[test]
fn native_last_strong_drop_and_weak_non_resurrection() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            if let Some(options) = options(runtime, optimization) {
                Image::new().execute(LIFECYCLE, &options);
            }
        }
    }
}

const TASKS: &str = r#"
import std::sync;
import std::sync::atomic;
void work(sync::Arc<atomic::Atomic<i32>> counter) {
    for(i32 i=0;i<1000;i+=1) {
        auto another=counter.clone();
        another.get().fetch_add(1,atomic::Ordering::SeqCst);
        auto weak=another.downgrade();
        match(weak.upgrade()){Option::Some(a)=>{if(a.get().load(atomic::Ordering::Relaxed)<1){panic("count");}},Option::None=>{panic("live");}};
    }
}
i32 main() {
    match(sync::Arc::new(atomic::Atomic::new(0))) {
        Result::Ok(a)=>{
            scope {
                auto first=spawn work(a.clone());
                auto second=spawn work(a.clone());
            }
            if(a.get().load(atomic::Ordering::SeqCst)!=2000){return 23;}
        },
        Result::Err(_)=>{return 24;}
    };
    return 0;
}
"#;

#[test]
fn native_tasks_clone_and_upgrade_shared_atomic() {
    if let Some(options) = options(Runtime::Llam, Optimization::O2) {
        Image::new().execute(TASKS, &options);
    }
}

#[test]
fn native_shared_payload_drop_runs_on_child_cancellation() {
    let source = r#"
        import std::sync;
        import std::sync::atomic;
        struct Watch<'a>{&'a atomic::Atomic<i32> drops;}
        impl<'a> Drop for Watch<'a>{
            @effects(write_memory) @bounded
            void drop(&mut self){self.drops.fetch_add(1,atomic::Ordering::SeqCst);}
        }
        void endless(sync::Arc<Watch> value){while(true){value.get().drops.load(atomic::Ordering::Relaxed);}}
        i32 main(){
            auto drops=atomic::Atomic::new(0);
            match(sync::Arc::new(Watch {drops:&drops})){
                Result::Ok(a)=>{scope {
                    match(spawn endless(move a)){
                        Result::Ok(t)=>{
                            t.cancel();
                            match(t.join()){Result::Err(_)=>{},Result::Ok(_)=>{return 31;}};
                        },Result::Err(_)=>{return 32;}
                    };
                }},Result::Err(_)=>{return 33;}
            };
            return if(drops.load(atomic::Ordering::SeqCst)==1){0}else{34};
        }
    "#;
    if let Some(options) = options(Runtime::Llam, Optimization::O2) {
        Image::new().execute(source, &options);
    }
}
