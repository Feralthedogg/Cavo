use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
use std::{
    env::consts::EXE_SUFFIX,
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

pub fn source(text: &str) -> Compilation {
    let mut c = Compilation::with_std();
    let f = c.sources.add("channel.cavo", text.into()).unwrap();
    c.parse(f);
    c
}
pub fn diagnostic(c: &Compilation) -> String {
    c.diagnostics.iter().map(|d| d.render(&c.sources)).collect()
}
pub fn accepts(text: &str) {
    let mut c = source(text);
    assert!(c.check_executable().is_some(), "{}", diagnostic(&c));
}
pub fn rejects(text: &str, code: &str) {
    let mut c = source(text);
    assert!(c.check_executable().is_none());
    assert!(
        c.diagnostics.iter().any(|d| d.code.starts_with(code)),
        "{}",
        diagnostic(&c)
    );
}

pub struct Image(pub PathBuf);
impl Image {
    pub fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target")
            .join(format!(
                "channel-native-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
    pub fn program(&self) -> PathBuf {
        self.0.join(format!("program{EXE_SUFFIX}"))
    }
    pub fn build(&self, text: &str, optimization: Optimization) -> bool {
        self.build_runtime(text, Runtime::Llam, optimization)
    }
    pub fn build_runtime(&self, text: &str, runtime: Runtime, optimization: Optimization) -> bool {
        let llvm = std::env::var_os("CAVO_LLVM_BIN")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("/opt/homebrew/opt/llvm/bin"));
        let sdk = std::env::var_os("CAVO_LLAM_SDK")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                self.0
                    .parent()
                    .unwrap()
                    .join("cavo-native-sdk")
                    .join(native::LLAM_SDK_DIRECTORY)
            });
        if !llvm.join(format!("llc{EXE_SUFFIX}")).is_file()
            || runtime == Runtime::Llam && !sdk.join("cavo-sdk.json").is_file()
        {
            assert!(
                std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                    && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
                "required native tools or SDK unavailable at {} and {}",
                llvm.display(),
                sdk.display()
            );
            return false;
        }
        let mut c = source(text);
        let mut p = c
            .check_executable()
            .unwrap_or_else(|| panic!("{}", diagnostic(&c)));
        let o = Options {
            runtime,
            optimization,
            llvm_bin: Some(llvm),
            llam_sdk: Some(sdk),
            ..Options::default()
        };
        native::build(
            &mut p,
            &c.symbols,
            &o,
            OutputKind::Executable,
            &self.program(),
        )
        .unwrap_or_else(|e| panic!("{e:#?}\n{}", p.analysis.borrows.dump()));
        true
    }
    pub fn run(&self) {
        self.run_with_timeout(Duration::from_secs(20));
    }
    pub fn run_with_timeout(&self, timeout: Duration) {
        let mut child = Command::new(self.program()).spawn().unwrap();
        let deadline = Instant::now() + timeout;
        loop {
            if let Some(s) = child.try_wait().unwrap() {
                assert_eq!(s.code(), Some(0));
                break;
            }
            if Instant::now() >= deadline {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("native fixture exceeded the {timeout:?} deadline");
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
