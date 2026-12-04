use super::{identity, read, timing, write_owned};
use crate::{Compilation, modular::capsule::CheckedInterface};
use std::{path::Path, sync::OnceLock, time::Instant};

pub(in crate::driver::incremental) const MAGIC: &[u8; 8] = b"CAVOSTD1";

/// A proof for the immutable, automatically loaded std sources. Added std
/// modules or a program that needs std implementations use ordinary checking.
pub(in crate::driver::incremental) struct Bundled<'a> {
    directory: &'a Path,
    verified: OnceLock<bool>,
}

impl<'a> Bundled<'a> {
    pub(super) fn new(directory: &'a Path) -> Self {
        Self {
            directory,
            verified: OnceLock::new(),
        }
    }

    pub(in crate::driver::incremental) fn check<Input, Checked>(
        &self,
        name: &str,
        load: impl FnOnce() -> Result<(Compilation, Input), String>,
        check: impl Fn(&mut Compilation, &Input) -> Result<Checked, String>,
    ) -> Result<(Compilation, Input, Checked), String> {
        let started = Instant::now();
        let (mut compilation, input) = load()?;
        let mut verification_wait = std::time::Duration::ZERO;
        if compilation.can_reuse_bundled_bodies() {
            compilation.omit_bundled_bodies = true;
            if let Ok(result) = check(&mut compilation, &input) {
                let verifying = Instant::now();
                if *self.verified.get_or_init(|| self.verify()) {
                    trace(name, "bodies reused");
                    timing("check", name, verifying.duration_since(started));
                    return Ok((compilation, input, result));
                }
                verification_wait = verifying.elapsed();
            }
            // The resolved HIR and reports are local to the attempt.
            // Existing AST, symbols, and derived declarations are still valid.
            compilation.omit_bundled_bodies = false;
            compilation.diagnostics.clear();
        }
        let result = check(&mut compilation, &input)?;
        if compilation.stdlib_loaded {
            let outcome = if compilation.bundled_interfaces.is_empty() {
                "full bodies"
            } else {
                "standard interfaces applied"
            };
            trace(name, outcome);
        }
        timing("check", name, started.elapsed() - verification_wait);
        Ok((compilation, input, result))
    }

    fn verify(&self) -> bool {
        let started = Instant::now();
        let path = self.directory.join("stdlib.check");
        // BUILD_ID covers the compiler and all bundled sources.
        let key = identity("cavo.stdlib.body-check.v1", &[]);
        let mut record = [0; 40];
        record[..MAGIC.len()].copy_from_slice(MAGIC);
        record[MAGIC.len()..].copy_from_slice(&key.0);
        if read(&path, record.len()).is_some_and(|data| data == record) {
            timing("stdlib", "hit", started.elapsed());
            return true;
        }
        if CheckedInterface::check(&mut Compilation::with_std(), &[]).is_err() {
            timing("stdlib", "unavailable", started.elapsed());
            return false;
        }
        write_owned(&path, &record, MAGIC);
        timing("stdlib", "verified", started.elapsed());
        true
    }
}

fn trace(name: &str, outcome: &str) {
    if super::super::trace() {
        eprintln!("cavo cache: native stdlib {name} {outcome}");
    }
}
