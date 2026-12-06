//! Compiler-owned output records. Names, age and ignore rules never authorize
//! deletion: clean checks an exact ordinary path and its recorded content hash.
use crate::{
    artifact::{atomic_bytes, ordinary_or_missing, reserve_text},
    external::{
        Digest,
        digest::sha256,
        json::{self, Json},
    },
};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Seek, SeekFrom, Write},
    path::{Component, Path, PathBuf},
};

const LOCK: &str = "cavoite-output-lock-v1\n";
pub(super) struct Store {
    pub root: PathBuf,
    _lock: File,
}
pub(super) struct Clean {
    pub removed: usize,
    pub cached: usize,
    pub preserved: Vec<(PathBuf, String)>,
}

#[derive(Clone, Copy, Default)]
pub(super) struct BuildReceipt {
    pub input: Option<Digest>,
    pub link: Option<Digest>,
}

impl Store {
    pub(super) fn cache_directory(&self, name: &str) -> Result<PathBuf, String> {
        if !matches!(name, "incremental" | "deps") {
            return Err("invalid native cache directory".into());
        }
        let path = self.root.join(name);
        directory(&path)?;
        Ok(path)
    }

    pub fn open(project: &Path) -> Result<Self, String> {
        let project = project.canonicalize().map_err(|error| error.to_string())?;
        let target = project.join("target");
        directory(&target)?;
        let root = target.join("cavo");
        directory(&root)?;
        let path = root.join(".cavo-lock");
        ordinary_or_missing(&path)?;
        let mut lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&path)
            .map_err(|error| error.to_string())?;
        lock.try_lock().map_err(|error| {
            format!(
                "another Cavo build, run or clean owns {}: {error}",
                root.display()
            )
        })?;
        let mut marker = String::new();
        (&mut lock)
            .take(128)
            .read_to_string(&mut marker)
            .map_err(|error| error.to_string())?;
        if marker.is_empty() {
            lock.seek(SeekFrom::Start(0))
                .map_err(|error| error.to_string())?;
            lock.write_all(LOCK.as_bytes())
                .map_err(|error| error.to_string())?;
        } else if marker != LOCK {
            return Err("the output lock is not owned by cavoite".into());
        }
        Ok(Self { root, _lock: lock })
    }

    pub fn output(
        &self,
        triple: &str,
        profile: &str,
        name: &str,
        extension: Option<&str>,
    ) -> Result<PathBuf, String> {
        if !safe_component(triple) || !matches!(profile, "debug" | "release") {
            return Err("invalid native output target/profile".into());
        }
        let target = self.root.join(triple);
        directory(&target)?;
        let parent = target.join(profile);
        directory(&parent)?;
        let mut file = PathBuf::from(name);
        if file.components().count() != 1
            || !matches!(file.components().next(), Some(Component::Normal(_)))
        {
            return Err("output name must be a single file name".into());
        }
        if let Some(extension) = extension {
            let mut name = file.into_os_string();
            name.push(".");
            name.push(extension);
            file = PathBuf::from(name);
        }
        let path = parent.join(file);
        ordinary_or_missing(&path)?;
        if path.exists() {
            let record = self.record_path(&path)?;
            let entry = read_record(&record).map_err(|message| {
                format!(
                    "preserved unowned output {}: {message}; choose an explicit -o path",
                    path.display()
                )
            })?;
            if entry.0 != self.relative(&path)? || entry.1 != file_hash(&path)? {
                return Err(format!(
                    "{} is unowned or modified; choose an explicit -o path",
                    path.display()
                ));
            }
        }
        Ok(path)
    }

    pub fn record(&self, path: &Path) -> Result<(), String> {
        self.record_build(path, BuildReceipt::default())
    }

    /// The caller previously opened this default output through `output`,
    /// which checked its content and ownership while holding the same lock.
    pub fn build_receipt(&self, path: &Path) -> Option<BuildReceipt> {
        let metadata = fs::symlink_metadata(path).ok()?;
        if !metadata.is_file() {
            return None;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            if metadata.permissions().mode() & 0o111 == 0 {
                return None;
            }
        }
        Some(read_record(&self.record_path(path).ok()?).ok()?.2)
    }

    pub fn record_build(&self, path: &Path, receipt: BuildReceipt) -> Result<(), String> {
        let parent = path
            .parent()
            .ok_or("output has no parent")?
            .canonicalize()
            .map_err(|error| error.to_string())?;
        let path = parent.join(path.file_name().ok_or("output has no name")?);
        if !path.starts_with(&self.root) {
            return Ok(());
        }
        check_path(&self.root, &path)?;
        let relative = self.relative(&path)?;
        let digest = file_hash(&path)?;
        let record = self.record_path(&path)?;
        directory(record.parent().expect("ownership directory"))?;
        ordinary_or_missing(&record)?;
        let mut text = format!(
            "{{\"schema\":1,\"tool\":\"cavoite\",\"path\":{},\"sha256\":{}",
            json::quote(&relative),
            json::quote(&digest.to_string())
        );
        for (field, value) in [("input", receipt.input), ("link", receipt.link)] {
            if let Some(key) = value {
                use std::fmt::Write as _;
                let _ = write!(text, ",\"{field}\":{}", json::quote(&key.to_string()));
            }
        }
        text.push_str("}\n");
        atomic_text(&record, &text)
    }

    fn relative(&self, path: &Path) -> Result<String, String> {
        let path = path
            .strip_prefix(&self.root)
            .map_err(|_| "output is outside the owned tree")?;
        let components = path
            .components()
            .map(|component| match component {
                Component::Normal(name) => name.to_str().ok_or("owned output names must be UTF-8"),
                _ => Err("invalid output path"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        if components.len() != 3
            || !safe_component(components[0])
            || !matches!(components[1], "debug" | "release")
        {
            return Err("owned output path must be target/profile/file".into());
        }
        Ok(components.join("/"))
    }

    fn record_path(&self, path: &Path) -> Result<PathBuf, String> {
        let key = self.record_key(path)?;
        Ok(self.root.join(".ownership").join(format!("{key}.json")))
    }

    pub(super) fn warning_receipt(&self, path: &Path) -> Result<PathBuf, String> {
        let key = self.record_key(path)?;
        let directory = self.cache_directory("incremental")?;
        Ok(directory.join(format!("native-warnings-{key}.check")))
    }

    fn record_key(&self, path: &Path) -> Result<String, String> {
        let relative = self.relative(path)?;
        Ok(sha256(relative.as_bytes())
            .to_string()
            .trim_start_matches("sha256:")
            .to_owned())
    }

    pub fn clean(&self) -> Result<Clean, String> {
        let mut result = Clean {
            removed: 0,
            cached: 0,
            preserved: Vec::new(),
        };
        self.clean_outputs(&mut result)?;
        super::incremental::cleanup::clean(&self.root, &mut result);
        Ok(result)
    }

    fn clean_outputs(&self, result: &mut Clean) -> Result<(), String> {
        let directory = self.root.join(".ownership");
        match fs::symlink_metadata(&directory) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            _ => ordinary_directory(&directory)?,
        }
        for (index, entry) in fs::read_dir(&directory)
            .map_err(|error| error.to_string())?
            .enumerate()
        {
            if index >= 100_000 {
                return Err("output ownership inventory exceeds its limit".into());
            }
            let entry = entry.map_err(|error| error.to_string())?;
            let path = entry.path();
            if !record_name(&path) {
                continue;
            }
            match self.clean_record(&path) {
                Ok(removed) => result.removed += usize::from(removed),
                Err(message) => result.preserved.push((path, message)),
            }
        }
        Ok(())
    }

    fn clean_record(&self, record: &Path) -> Result<bool, String> {
        let (relative, expected, _) = read_record(record)?;
        let path = self.root.join(&relative);
        if self.relative(&path)? != relative || self.record_path(&path)? != record {
            return Err("ownership path/key mismatch".into());
        }
        check_path(&self.root, &path)?;
        if !path.exists() {
            // A dangling link also has exists()==false; it is still user data.
            ordinary_or_missing(&path)?;
            fs::remove_file(record).map_err(|error| error.to_string())?;
            return Ok(false);
        }
        check_path(&self.root, &path)?;
        if file_hash(&path)? != expected {
            return Err(format!("preserved modified output {}", path.display()));
        }
        fs::remove_file(&path).map_err(|error| error.to_string())?;
        fs::remove_file(record).map_err(|error| error.to_string())?;
        if let Some(parent) = path.parent() {
            let _ = fs::remove_dir(parent);
        }
        Ok(true)
    }
}

fn safe_component(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 256
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.'))
        && value != "."
        && value != ".."
}
fn record_name(path: &Path) -> bool {
    path.file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| {
            name.len() == 69
                && name.ends_with(".json")
                && name[..64].bytes().all(|byte| byte.is_ascii_hexdigit())
        })
}
fn ordinary_directory(path: &Path) -> Result<(), String> {
    let metadata = fs::symlink_metadata(path).map_err(|error| error.to_string())?;
    if metadata.is_dir() && !metadata.file_type().is_symlink() {
        Ok(())
    } else {
        Err(format!("{} must be an ordinary directory", path.display()))
    }
}
fn directory(path: &Path) -> Result<(), String> {
    match fs::create_dir(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => ordinary_directory(path),
        Err(error) => Err(format!("{}: {error}", path.display())),
    }
}
fn check_path(root: &Path, path: &Path) -> Result<(), String> {
    let relative = path
        .strip_prefix(root)
        .map_err(|_| "output escaped the owned root")?;
    let mut parent = root.to_path_buf();
    for component in relative.components() {
        let Component::Normal(component) = component else {
            return Err("output contains a traversal component".into());
        };
        parent.push(component);
        if parent != path {
            ordinary_directory(&parent)?;
        } else {
            ordinary_or_missing(&parent)?;
        }
    }
    Ok(())
}
fn file_hash(path: &Path) -> Result<Digest, String> {
    ordinary_or_missing(path)?;
    let file = File::open(path).map_err(|error| error.to_string())?;
    if file.metadata().map_err(|error| error.to_string())?.len() > 256 * 1024 * 1024 {
        return Err("output exceeds the 256 MiB ownership hashing limit".into());
    }
    let mut bytes = Vec::new();
    file.take(256 * 1024 * 1024 + 1)
        .read_to_end(&mut bytes)
        .map_err(|error| error.to_string())?;
    if bytes.len() > 256 * 1024 * 1024 {
        return Err("output changed beyond its ownership hashing limit".into());
    }
    Ok(sha256(&bytes))
}
fn read_record(path: &Path) -> Result<(String, Digest, BuildReceipt), String> {
    ordinary_or_missing(path)?;
    let file = File::open(path).map_err(|error| error.to_string())?;
    let mut text = String::new();
    file.take(4097)
        .read_to_string(&mut text)
        .map_err(|error| error.to_string())?;
    let Json::Object(mut record) = json::parse_bounded(&text, 4096, 16)? else {
        return Err("invalid ownership record".into());
    };
    if !matches!(record.remove("schema"), Some(Json::Number(1)))
        || !matches!(record.remove("tool"), Some(Json::String(value)) if value == "cavoite")
    {
        return Err("unrecognized ownership record".into());
    }
    let Some(Json::String(path)) = record.remove("path") else {
        return Err("missing owned path".into());
    };
    let Some(Json::String(digest)) = record.remove("sha256") else {
        return Err("missing owned hash".into());
    };
    let receipt = BuildReceipt {
        input: read_key(record.remove("input"))?,
        link: read_key(record.remove("link"))?,
    };
    if !record.is_empty() {
        return Err("unknown ownership record field".into());
    }
    Ok((
        path,
        Digest::parse(&digest).ok_or("invalid owned hash")?,
        receipt,
    ))
}

fn read_key(value: Option<Json>) -> Result<Option<Digest>, String> {
    match value {
        Some(Json::String(value)) => Digest::parse(&value)
            .map(Some)
            .ok_or("invalid build hash".into()),
        None => Ok(None),
        _ => Err("invalid build hash".into()),
    }
}

pub(super) fn atomic_text(path: &Path, text: &str) -> Result<(), String> {
    atomic_bytes(path, text.as_bytes())
}

pub(super) fn canonical_explicit(path: &Path) -> Result<PathBuf, String> {
    ordinary_or_missing(path)?;
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
        .canonicalize()
        .map_err(|error| error.to_string())?;
    let name = path.file_name().ok_or("output has no file name")?;
    Ok(parent.join(name))
}

pub(super) fn publish_executable(source: &Path, destination: &Path) -> Result<(), String> {
    ordinary_or_missing(destination)?;
    let source_meta = fs::symlink_metadata(source).map_err(|error| error.to_string())?;
    if !source_meta.is_file() || source_meta.file_type().is_symlink() {
        return Err(format!("{} must be an ordinary file", source.display()));
    }
    if same_file(source, destination, &source_meta)? {
        return Ok(());
    }
    let parent = destination.parent().ok_or("output has no parent")?;
    let (mut temporary_file, temporary) = reserve_text(parent)?;
    let result = (|| {
        let mut input = File::open(source).map_err(|error| error.to_string())?;
        std::io::copy(&mut input, &mut temporary_file).map_err(|error| error.to_string())?;
        temporary_file
            .set_permissions(source_meta.permissions())
            .map_err(|error| error.to_string())?;
        drop(temporary_file);
        fs::rename(&temporary, destination).map_err(|error| error.to_string())
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}

fn same_file(
    source: &Path,
    destination: &Path,
    source_meta: &fs::Metadata,
) -> Result<bool, String> {
    let dest_meta = match fs::symlink_metadata(destination) {
        Ok(meta) => meta,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(error) => return Err(error.to_string()),
    };
    if dest_meta.len() != source_meta.len() || dest_meta.permissions() != source_meta.permissions()
    {
        return Ok(false);
    }
    let mut left = File::open(source).map_err(|error| error.to_string())?;
    let mut right = File::open(destination).map_err(|error| error.to_string())?;
    let mut left_buf = [0u8; 64 * 1024];
    let mut right_buf = [0u8; 64 * 1024];
    loop {
        let count = left
            .read(&mut left_buf)
            .map_err(|error| error.to_string())?;
        if count == 0 {
            return Ok(true);
        }
        right
            .read_exact(&mut right_buf[..count])
            .map_err(|error| error.to_string())?;
        if left_buf[..count] != right_buf[..count] {
            return Ok(false);
        }
    }
}
