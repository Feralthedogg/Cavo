//! Atomic file publication shared by driver and native artifact storage.
use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};

pub(crate) fn atomic_bytes(path: &Path, bytes: &[u8]) -> Result<(), String> {
    write_bytes(path, bytes, None)
}

pub(crate) fn rewrite_source(path: &Path, original: &str, text: &str) -> Result<(), String> {
    write_bytes(path, text.as_bytes(), Some(original))
}

pub(crate) fn ordinary_or_missing(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.is_file() && !metadata.file_type().is_symlink() => Ok(()),
        Ok(_) => Err(format!("{} must be an ordinary file", path.display())),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error.to_string()),
    }
}

fn write_bytes(path: &Path, bytes: &[u8], original: Option<&str>) -> Result<(), String> {
    ordinary_or_missing(path)?;
    let (mut file, temporary) = reserve_text(path.parent().ok_or("output has no parent")?)?;
    let result = (|| {
        file.write_all(bytes).map_err(|error| error.to_string())?;
        if let Some(original) = original {
            let actual = fs::read_to_string(path).map_err(|error| error.to_string())?;
            if actual != original {
                return Err("source changed while formatting".into());
            }
            let permissions = fs::symlink_metadata(path)
                .map_err(|error| error.to_string())?
                .permissions();
            file.set_permissions(permissions)
                .map_err(|error| error.to_string())?;
        }
        drop(file);
        fs::rename(&temporary, path).map_err(|error| error.to_string())
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}

pub(crate) fn reserve_text(parent: &Path) -> Result<(File, PathBuf), String> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    for _ in 0..100 {
        let path = parent.join(format!(
            ".cavo-write-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        match OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(file) => return Ok((file, path)),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error.to_string()),
        }
    }
    Err("could not reserve an atomic output file".into())
}
