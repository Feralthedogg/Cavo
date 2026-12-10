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
        .add("locks.cavo", source.into())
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
            "locks-native-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn execute(&self, source: &str, options: &Options) -> String {
        self.build(source, options);
        self.run()
    }

    fn build(&self, source: &str, options: &Options) {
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
        .unwrap_or_else(|e| panic!("{e:#?}\n{}", program.analysis.borrows.dump()));
    }

    fn run(&self) -> String {
        let output = self.0.join("program");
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
                panic!("lock program did not terminate");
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
            "lock tests require LLVM and qualified SDK"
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
fn lock_source_api_preserves_guard_lifetime_and_storage() {
    accepts(
        "i32 main(){return match(std::sync::Mutex::new(1)){Result::Ok(m)=>{auto g=m.lock();*g.get_mut()=42;*g.get()-42},Result::Err(_)=>1};}",
    );
    rejects(
        "impl<T> Copy for std::sync::Mutex<T>{} i32 main(){return 0;}",
        "E-COPY",
    );
    rejects(
        "impl<'a,T> Drop for std::sync::MutexGuard<'a,T>{void drop(&mut self){}} i32 main(){return 0;}",
        "E-LOCK-DROP",
    );
    rejects(
        "i32 main(){std::sync::Mutex<i32> m=std::sync::Mutex {};return 0;}",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "Result<std::sync::MutexGuard<'a,i32>,AllocError> bad<'a>(){return match(std::sync::Mutex::new(1)){Result::Ok(m)=>Result::Ok(m.lock()),Result::Err(_)=>Result::Err(AllocError {})};} i32 main(){return 0;}",
        "E-BORROW",
    );
    rejects(
        "struct Piece {i32 x;} i32 main(){return match(std::sync::Mutex::new(Piece{x:1})){Result::Ok(m)=>{auto g=m.lock();auto p=move *g.get_mut();p.x},Result::Err(_)=>1};}",
        "E-MOVE-REFERENCE",
    );
    rejects(
        "impl<'a,T> Copy for std::sync::MutexGuard<'a,T>{} i32 main(){return 0;}",
        "E-COPY",
    );
    rejects(
        "&'a i32 bad<'a>(&'a std::sync::Mutex<i32> m){auto g=m.lock();return g.get();} i32 main(){return 0;}",
        "E-BORROW",
    );
    rejects(
        "void bad(&std::sync::MutexGuard<i32> g){g.owner;} i32 main(){return 0;}",
        "E-LOCK-STORAGE",
    );
}

#[test]
fn guards_cannot_be_transferred_to_a_child() {
    rejects(
        "void child(std::sync::MutexGuard<i32> g){} i32 main(){match(std::sync::Mutex::new(1)){Result::Ok(m)=>{auto g=m.lock();scope{auto t=spawn child(move g);}},Result::Err(_)=>{}};return 0;}",
        "E-TASK-TRANSFER",
    );
}

#[test]
fn a_live_guard_still_prohibits_an_ordinary_parking_call() {
    rejects(
        "void child(&std::sync::Mutex<i32> m){auto g=m.lock();std::io::println(\"held\");*g.get();} i32 main(){match(std::sync::Mutex::new(1)){Result::Ok(m)=>{scope{auto t=spawn child(&m);}},Result::Err(_)=>{}};return 0;}",
        "E-TASK-LIVE",
    );
}

#[test]
fn reference_bearing_shared_payloads_require_alias_coverage() {
    for source in [
        "i32 main(){i32 value=1;return match(std::sync::Mutex::new(&value)){Result::Ok(m)=>{auto g=m.lock();**g.get()-1},Result::Err(_)=>1};}",
        "i32 main(){i32 value=1;return match(std::sync::RwLock::new(&value)){Result::Ok(m)=>{auto g=m.read();**g.get()-1},Result::Err(_)=>1};}",
        "i32 main(){i32 value=1;match(std::channel::bounded::<&i32>(1)){Result::Ok(q)=>{_=q.sender.send(&value);},Result::Err(_)=>{}};return 0;}",
    ] {
        rejects_unmodeled_shared_payload(source);
    }
}

fn rejects_unmodeled_shared_payload(source: &str) {
    let mut c = compilation(source);
    let program = c.check_executable();
    assert!(program.is_some(), "{}", diagnostics(&c));
    assert!(
        c.mir_analysis
            .as_ref()
            .unwrap()
            .borrows
            .functions
            .iter()
            .any(|f| f.gaps.iter().any(|g| matches!(
                g.kind,
                cavo_compiler::mir::borrow::GapKind::CallReferenceEffects
                    | cavo_compiler::mir::borrow::GapKind::UnknownOrigin
            )))
    );
    let Some(options) = options(Runtime::Llam, Optimization::O2) else {
        return;
    };
    let mut program = program.unwrap();
    let image = Image::new();
    let e = native::build(
        &mut program,
        &c.symbols,
        &options,
        OutputKind::Executable,
        &image.0.join("program"),
    )
    .err()
    .expect("origin-bearing shared storage requires a heap alias proof");
    assert_eq!(e.code, "E-CODEGEN-COVERAGE", "{e:?}");
}

const MUTEX: &str = r#"
import std::sync;
void add(&sync::Mutex<i32> m){
    for(i32 i=0;i<100;i+=1){auto guard=m.lock();*guard.get_mut()+=1;}
}
i32 main(){
    auto m=match(sync::Mutex::new(0)){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
    scope {
        match(spawn add(&m)){Result::Ok(_)=>{},Result::Err(_)=>{return 92;}};
        match(spawn add(&m)){Result::Ok(_)=>{},Result::Err(_)=>{return 93;}};
    }
    auto guard=m.lock();
    return if(*guard.get()==200){0}else{94};
}
"#;

#[test]
fn native_mutex_guards_serialize_scoped_children() {
    for optimization in [Optimization::O0, Optimization::O2] {
        if let Some(options) = options(Runtime::Llam, optimization) {
            let image = Image::new();
            image.build(MUTEX, &options);
            for _ in 0..30 {
                image.run();
            }
        }
    }
}

#[test]
fn timed_mutex_checks_guard_lifetime_and_effects() {
    rejects(
        r#"
        import std::sync;
        import std::time;
        Option<sync::MutexGuard<'a, i32>> escape<'a>(time::Deadline deadline) {
            auto m = match (sync::Mutex::new(0)) {
                Result::Ok(value) => move value, Result::Err(_) => { return Option::None; }
            };
            return m.lock_until(deadline);
        }
        i32 main() { return 0; }
        "#,
        "E-BORROW",
    );
    rejects(
        r#"
        import std::sync;
        import std::time;
        void cleanup(&sync::Mutex<i32> m, time::Deadline deadline) {
            defer { m.lock_until(deadline); }
        }
        i32 main() { return 0; }
        "#,
        "E-DEFER-EFFECT",
    );
}

const TIMED_MUTEX: &str = r#"
    import std::sync;
    import std::sync::atomic;
    import std::time;

    time::Deadline after_ms(u64 millis) {
        return match (time::Deadline::after(time::Duration::from_nanos(millis * 1000000))) {
            Option::Some(deadline) => deadline, Option::None => time::Deadline::at(time::Instant::now())
        };
    }

    void hold(&sync::Mutex<i32> m, &atomic::Atomic<u32> held) {
        auto guard = m.lock();
        held.store(1, atomic::Ordering::Release);
        while (held.load(atomic::Ordering::Acquire) == 1) {}
    }

    void waiter(&sync::Mutex<i32> m, &atomic::Atomic<u32> state) {
        auto deadline = after_ms(5000);
        defer(cancel) { state.store(2, atomic::Ordering::Release); }
        state.store(1, atomic::Ordering::Release);
        m.lock_until(deadline);
        panic("contended lock returned before cancellation");
    }

    i32 try_contended(&sync::Mutex<i32> m) {
        auto held = atomic::Atomic::new(0u32);
        auto state = atomic::Atomic::new(0u32);
        scope {
            match (spawn hold(m, &held)) {
                Result::Ok(t) => { t.ignore_result(); }, Result::Err(_) => { return 91; }
            };
            while (held.load(atomic::Ordering::Acquire) == 0) {}
            auto deadline = after_ms(30);
            match (m.lock_until(deadline)) {
                Option::Some(_) => { return 92; }, Option::None => {}
            };
            if (!deadline.elapsed()) { return 93; }
            match (spawn waiter(m, &state)) {
                Result::Ok(t) => {
                    while (state.load(atomic::Ordering::Acquire) == 0) {}
                    time::sleep_until(after_ms(3));
                    t.cancel();
                    match (t.join()) {
                        Result::Err(std::task::TaskError::Cancelled) => {},
                        _ => { return 94; }
                    };
                },
                Result::Err(_) => { return 95; }
            };
            if (state.load(atomic::Ordering::Acquire) != 2) { return 96; }
            held.store(2, atomic::Ordering::Release);
        }
        return 0;
    }

    i32 main() {
        auto m = match (sync::Mutex::new(41)) {
            Result::Ok(value) => move value, Result::Err(_) => { return 97; }
        };
        match (m.lock_until(time::Deadline::at(time::Instant::now()))) {
            Option::Some(_) => { return 98; }, Option::None => {}
        };
        i32 contended = try_contended(&m);
        if (contended != 0) { return contended; }
        {
            auto guard = match (m.lock_until(after_ms(5000))) {
                Option::Some(acquired) => move acquired, Option::None => { return 99; }
            };
            *guard.get_mut() += 1;
        }
        auto guard = m.lock();
        return *guard.get() - 42;
    }
"#;

#[test]
fn native_timed_mutex_expires_and_cancels_under_contention() {
    for optimization in [Optimization::O0, Optimization::O2] {
        if let Some(options) = options(Runtime::Llam, optimization) {
            let image = Image::new();
            image.build(TIMED_MUTEX, &options);
            for _ in 0..10 {
                image.run();
            }
        }
    }
}

const CONDVAR: &str = r#"
import std::sync;
void produce(&sync::Mutex<i32> m,&sync::Condvar c){
    auto guard=m.lock();*guard.get_mut()=42;c.notify_one();
}
i32 main(){
    auto m=match(sync::Mutex::new(0)){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
    auto c=match(sync::Condvar::new()){Result::Ok(v)=>move v,Result::Err(_)=>{return 92;}};
    scope {
        match(spawn produce(&m,&c)){Result::Ok(_)=>{},Result::Err(_)=>{return 93;}};
        {
            auto guard=m.lock();
            while(*guard.get()!=42){guard=c.wait(move guard);}
            if(*guard.get()!=42){return 94;}
        }
    }
    c.notify_all();
    return 0;
}
"#;

#[test]
fn native_condvar_consumes_and_reacquires_guard() {
    for optimization in [Optimization::O0, Optimization::O2] {
        if let Some(options) = options(Runtime::Llam, optimization) {
            let image = Image::new();
            image.build(CONDVAR, &options);
            for _ in 0..30 {
                image.run();
            }
        }
    }
}

#[test]
fn native_cancelled_condvar_wait_unlocks_before_cleanup() {
    let source = r#"
        import std::sync;
        import std::sync::atomic;
        void waiter(&sync::Mutex<i32> m,&sync::Condvar c,&atomic::Atomic<bool> entered){
            auto guard=m.lock();
            entered.store(true,atomic::Ordering::Release);
            while(true){guard=c.wait(move guard);}
        }
        i32 main(){
            auto m=match(sync::Mutex::new(0)){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
            auto c=match(sync::Condvar::new()){Result::Ok(v)=>move v,Result::Err(_)=>{return 92;}};
            auto entered=atomic::Atomic::new(false);
            scope{
                match(spawn waiter(&m,&c,&entered)){
                    Result::Ok(t)=>{
                        while(!entered.load(atomic::Ordering::Acquire)){}
                        t.cancel();
                        match(t.join()){Result::Err(std::task::TaskError::Cancelled)=>{},_=>{return 93;}};
                    },Result::Err(_)=>{return 94;}
                };
            }
            auto guard=m.lock();*guard.get_mut()=42;
            return if(*guard.get()==42){0}else{95};
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        if let Some(options) = options(Runtime::Llam, optimization) {
            Image::new().execute(source, &options);
        }
    }
}

#[test]
fn native_mutex_payload_is_destroyed_exactly_once() {
    let source = r#"
        struct Note<'a>{&'a mut i32 drops;}
        impl<'a> Drop for Note<'a>{void drop(&mut self){*self.drops+=1;}}
        i32 main(){
            i32 drops=0;
            {match(std::sync::Mutex::new(Note {drops:&mut drops})){Result::Ok(_)=>{},Result::Err(_)=>{return 91;}};}
            return if(drops==1){0}else{92};
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        if let Some(options) = options(Runtime::Llam, optimization) {
            Image::new().execute(source, &options);
        }
    }
}

#[test]
fn lock_operations_require_the_runtime() {
    let Some(options) = options(Runtime::None, Optimization::O2) else {
        return;
    };
    let mut c = compilation(
        "i32 main(){match(std::sync::Mutex::new(0)){Result::Ok(_)=>{},Result::Err(_)=>{}};return 0;}",
    );
    let mut program = c
        .check_executable()
        .unwrap_or_else(|| panic!("{}", diagnostics(&c)));
    let image = Image::new();
    let e = native::build(
        &mut program,
        &c.symbols,
        &options,
        OutputKind::Executable,
        &image.0.join("program"),
    )
    .err()
    .expect("runtime-free mutex operation must be rejected");
    assert_eq!(e.code, "E-RUNTIME-SYNC", "{e:?}");
}

#[test]
fn native_arc_mutex_owns_a_vector_shared_by_children() {
    let source = r#"
        import std::sync;
        void append(sync::Arc<sync::Mutex<Vec<i32>>> shared){
            for(i32 i=0;i<20;i+=1){
                auto guard=shared.get().lock();
                match(guard.get_mut().push(i)){Result::Ok(_)=>{},Result::Err(_)=>{panic("oom");}};
            }
        }
        i32 main(){
            auto mutex=match(sync::Mutex::new(Vec::<i32>::new())){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
            auto shared=match(sync::Arc::new(move mutex)){Result::Ok(v)=>move v,Result::Err(_)=>{return 92;}};
            scope{
                match(spawn append(shared.clone())){Result::Ok(_)=>{},Result::Err(_)=>{return 93;}};
                match(spawn append(shared.clone())){Result::Ok(_)=>{},Result::Err(_)=>{return 94;}};
            }
            auto guard=shared.get().lock();
            return if(guard.get().len()==40){0}else{95};
        }
    "#;
    if let Some(options) = options(Runtime::Llam, Optimization::O2) {
        Image::new().execute(source, &options);
    }
}

#[test]
fn rwlock_provider_is_bundled() {
    let mut forged = compilation(
        r#"
        import std::sync;
        @intrinsic(rw_read_view) @effects() @bounded
        &'a i32 forged<'a>(&'a sync::RwLockReadGuard<i32> guard);
        i32 main() { return 0; }
        "#,
    );
    assert!(forged.check_executable().is_none(), "forged view compiled");
    assert!(
        diagnostics(&forged).contains("requires the bundled guard implementation"),
        "{}",
        diagnostics(&forged)
    );
}

#[test]
fn rwlock_guard_borrows_do_not_escape_or_suspend() {
    rejects(
        r#"
        import std::sync;
        &'a i32 bad<'a>(&'a sync::RwLock<i32> lock) {
            auto guard = lock.read();
            return guard.get();
        }
        i32 main() { return 0; }
        "#,
        "E-BORROW",
    );
    rejects(
        r#"
        import std::sync;
        import std::task;
        import std::time;
        void other() {}
        void bad(&sync::RwLock<i32> lock, time::Deadline at) {
            scope {
                auto child = spawn other();
                auto guard = lock.read();
                time::sleep_until(at);
                i32 value = *guard.get();
            }
        }
        i32 main() { return 0; }
        "#,
        "E-TASK-LIVE",
    );
}

const RWLOCK: &str = r#"
    import std::sync;
    import std::sync::atomic;
    import std::task;
    import std::time;

    void reader(&sync::RwLock<i32> lock, &atomic::Atomic<u32> phase) {
        auto guard = lock.read();
        phase.store(1, atomic::Ordering::Release);
        while (phase.load(atomic::Ordering::Acquire) == 1) {}
        if (*guard.get() != 41) { phase.store(9, atomic::Ordering::Release); }
    }

    void blocked_writer(&sync::RwLock<i32> lock, &atomic::Atomic<bool> entered) {
        entered.store(true, atomic::Ordering::Release);
        auto guard = lock.write();
        *guard.get_mut() = 99;
    }

    Option<time::Deadline> deadline() {
        return time::Deadline::after(time::Duration::from_nanos(5000000));
    }

    bool reads(&sync::RwLock<i32> lock) {
        return match (deadline()) {
            Option::Some(at) => match (lock.read_until(at)) {
                Option::Some(guard) => *guard.get() == 41,
                Option::None => false
            },
            Option::None => false
        };
    }

    bool rejects_writer(&sync::RwLock<i32> lock) {
        return match (deadline()) {
            Option::Some(at) => lock.write_until(at).is_none(),
            Option::None => false
        };
    }

    bool cancel_waiter(&sync::RwLock<i32> lock) {
        auto entered = atomic::Atomic::new(false);
        scope {
            auto writer = match (spawn blocked_writer(lock, &entered)) {
                Result::Ok(child) => move child,
                Result::Err(_) => { return false; }
            };
            while (!entered.load(atomic::Ordering::Acquire)) {}
            // No new reader can acquire once the waiting writer has registered.
            bool queued = false;
            for (usize probe = 0; probe < 32; probe += 1) {
                if (!reads(lock)) { queued = true; break; }
                match (deadline()) {
                    Option::Some(at) => { time::sleep_until(at); },
                    Option::None => { break; }
                };
            }
            writer.cancel();
            bool stopped = match (writer.join()) {
                Result::Err(task::TaskError::Cancelled) => true,
                _ => false
            };
            return queued && stopped && reads(lock);
        }
        return false;
    }

    void hold_writer(&sync::RwLock<i32> lock, &atomic::Atomic<u32> phase) {
        auto guard = lock.write();
        *guard.get_mut() = 42;
        phase.store(1, atomic::Ordering::Release);
        while (phase.load(atomic::Ordering::Acquire) == 1) {}
    }

    bool writer_excludes_readers(&sync::RwLock<i32> lock) {
        auto phase = atomic::Atomic::new(0u32);
        scope {
            auto writer = match (spawn hold_writer(lock, &phase)) {
                Result::Ok(child) => move child,
                Result::Err(_) => { return false; }
            };
            while (phase.load(atomic::Ordering::Acquire) != 1) {}
            bool blocked = match (deadline()) {
                Option::Some(at) => lock.read_until(at).is_none(),
                Option::None => false
            };
            phase.store(2, atomic::Ordering::Release);
            return blocked && writer.join().is_ok();
        }
        return false;
    }

    bool parallel_readers(&sync::RwLock<i32> lock) {
        auto phase = atomic::Atomic::new(0u32);
        scope {
            auto task = match (spawn reader(lock, &phase)) {
                Result::Ok(child) => move child,
                Result::Err(_) => { return false; }
            };
            while (phase.load(atomic::Ordering::Acquire) != 1) {}
            bool passed = reads(lock) && rejects_writer(lock) && cancel_waiter(lock);
            phase.store(2, atomic::Ordering::Release);
            return passed && task.join().is_ok() && phase.load(atomic::Ordering::Acquire) == 2;
        }
        return false;
    }

    i32 main() {
        auto lock = match (sync::RwLock::new(41)) {
            Result::Ok(value) => move value,
            Result::Err(_) => { return 91; }
        };
        if (!parallel_readers(&lock)) { return 92; }
        if (!writer_excludes_readers(&lock)) { return 93; }
        auto last = lock.read();
        return *last.get() - 42;
    }
"#;

#[test]
fn native_rwlock_concurrent_readers_timed_and_cancelled_writers() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(options) = options(Runtime::Llam, optimization) else {
            return;
        };
        let image = Image::new();
        image.build(RWLOCK, &options);
        for _ in 0..3 {
            image.run();
        }
    }
}
