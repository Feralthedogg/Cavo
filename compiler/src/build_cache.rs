//! Cache identity, bounded reads and diagnostics shared by the build stages.
use crate::external::{Digest, digest::Sha256};
use std::{fs, io::Read, path::Path, time::Duration};

pub(crate) fn timing(stage: &str, unit: &str, elapsed: Duration) {
    if trace() {
        eprintln!(
            "cavo timing: {stage} {unit} {:.3} ms",
            elapsed.as_secs_f64() * 1_000.0
        );
    }
}

const BUILD_ID: &str = env!("CAVO_BUILD_ID");

pub(crate) fn trace() -> bool {
    std::env::var_os("CAVO_CACHE_TRACE").is_some()
}

pub(crate) fn workers(tasks: usize) -> usize {
    const MAX_WORKERS: usize = 16;
    std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(MAX_WORKERS)
        .min(tasks.max(1))
}

pub(crate) fn collect_worker_results<T, E>(
    results: impl Iterator<Item = Result<T, E>>,
    terminal: impl Fn(&E) -> bool,
) -> Result<Vec<T>, E> {
    let mut completed = Vec::new();
    let mut failure = None;
    for result in results {
        match result {
            Ok(value) => completed.push(value),
            Err(error) => {
                if failure
                    .as_ref()
                    .is_none_or(|earlier| !terminal(earlier) && terminal(&error))
                {
                    failure = Some(error);
                }
            }
        }
    }
    failure.map_or(Ok(completed), Err)
}

pub(crate) fn identity(domain: &str, fields: &[&[u8]]) -> Digest {
    identity_with(BUILD_ID, domain, fields)
}

/// The caller must provide all standard source dependencies independently.
pub(crate) fn compiler_identity(domain: &str, fields: &[&[u8]]) -> Digest {
    identity_with(env!("CAVO_COMPILER_ID"), domain, fields)
}

fn identity_with(revision: &str, domain: &str, fields: &[&[u8]]) -> Digest {
    let mut hash = Sha256::default();
    for field in [domain.as_bytes(), revision.as_bytes()]
        .into_iter()
        .chain(fields.iter().copied())
    {
        hash.update(&(field.len() as u64).to_le_bytes());
        hash.update(field);
    }
    hash.finish()
}

pub(crate) fn read(path: &Path, limit: usize) -> Option<Vec<u8>> {
    let metadata = fs::symlink_metadata(path).ok()?;
    if !metadata.is_file() || metadata.len() > limit as u64 {
        return None;
    }
    let file = fs::File::open(path).ok()?;
    let mut data = Vec::with_capacity(metadata.len() as usize);
    file.take(limit as u64 + 1).read_to_end(&mut data).ok()?;
    (data.len() <= limit).then_some(data)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streamed_identity_preserves_the_length_prefixed_encoding() {
        let data: Vec<_> = (0..130).collect();
        let actual = identity_with(
            "compiler-version",
            "package-check",
            &[b"", b"root\0name", &data],
        );
        assert_eq!(
            actual.to_string(),
            "sha256:55d1ae4f862c8d83905d09537f9bd867b7cdeae2c1398291840f8fa4da333e36"
        );
    }
}
