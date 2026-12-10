use super::{Dependency, Manifest, manifest};
use crate::{
    external::{
        digest::{Sha256, sha256},
        json,
    },
    modular::capsule::Source,
};
use std::{
    collections::BTreeMap,
    fmt::Write,
    io::Read,
    path::{Path, PathBuf},
    process::Command,
};
mod sources;
pub(crate) use sources::EditorInputs;
pub(super) use sources::{SourceInputs, collect_tests};

#[derive(Debug)]
pub struct Package<Content = String> {
    pub manifest: Manifest,
    pub directory: PathBuf,
    pub id: String,
    pub namespace: String,
    pub digest: Content,
    pub sources: Vec<Source>,
    pub dependencies: BTreeMap<String, usize>,
}
#[derive(Debug)]
pub struct Graph<Content = String> {
    pub packages: Vec<Package<Content>>,
    pub root: usize,
    pub lock_path: PathBuf,
}
struct Resolver<'a, Content, Fingerprint> {
    packages: Vec<Package<Content>>,
    visited: BTreeMap<PathBuf, usize>,
    active: Vec<PathBuf>,
    root: PathBuf,
    offline: bool,
    bytes: usize,
    inputs: SourceInputs<'a>,
    fingerprint: Fingerprint,
}

pub(super) fn load<Content>(
    path: &Path,
    offline: bool,
    mut inputs: SourceInputs<'_>,
    fingerprint: impl Fn(&str, &[Source]) -> Content,
) -> Result<Graph<Content>, String> {
    let path = inputs
        .canonical_manifest(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let root = path.parent().ok_or("manifest has no parent")?.to_owned();
    let lock_path = root.join("Cavo.lock");
    let mut resolver = Resolver {
        packages: Vec::new(),
        visited: BTreeMap::new(),
        active: Vec::new(),
        root,
        offline,
        bytes: 0,
        inputs,
        fingerprint,
    };
    let root = resolver.visit(path, None, None)?;
    Ok(Graph {
        packages: resolver.packages,
        root,
        lock_path,
    })
}

impl<Content, Fingerprint> Resolver<'_, Content, Fingerprint>
where
    Fingerprint: Fn(&str, &[Source]) -> Content,
{
    fn visit(
        &mut self,
        path: PathBuf,
        git_id: Option<String>,
        boundary: Option<PathBuf>,
    ) -> Result<usize, String> {
        if self.active.contains(&path) {
            return Err(format!("package dependency cycle at {}", path.display()));
        }
        if let Some(&index) = self.visited.get(&path) {
            return Ok(index);
        }
        if self.active.len() >= 64 || self.packages.len() + self.active.len() >= 1024 {
            return Err("package graph resource limit exceeded".into());
        }
        self.active.push(path.clone());
        let directory = path.parent().ok_or("manifest has no directory")?;
        let (manifest, text) = manifest::read(&path)?;
        let sources = self.inputs.collect(directory, &manifest.sources)?;
        self.bytes = self
            .bytes
            .saturating_add(sources.iter().map(|s| s.text.len()).sum::<usize>());
        if self.bytes > self.inputs.byte_limit() {
            return Err("package graph exceeds its source byte budget".into());
        }
        let source_id =
            git_id.unwrap_or_else(|| format!("path:{}", relative(&self.root, directory)));
        let identity = format!("{}@{}+{}", manifest.name, manifest.version, source_id);
        let namespace = format!(
            "__cavo_pkg_{}",
            &sha256(identity.as_bytes()).to_string()[7..31]
        );
        let digest = (self.fingerprint)(&text, &sources);
        let mut dependencies = BTreeMap::new();
        for (alias, dependency) in &manifest.dependencies {
            let (path, id, inherited_boundary) =
                self.dependency(directory, dependency, boundary.as_deref())?;
            dependencies.insert(alias.clone(), self.visit(path, id, inherited_boundary)?);
        }
        let index = self.packages.len();
        self.packages.push(Package {
            manifest,
            directory: directory.to_owned(),
            id: identity,
            namespace,
            digest,
            sources,
            dependencies,
        });
        self.visited.insert(path, index);
        self.active.pop();
        Ok(index)
    }

    fn dependency(
        &mut self,
        directory: &Path,
        dependency: &Dependency,
        boundary: Option<&Path>,
    ) -> Result<(PathBuf, Option<String>, Option<PathBuf>), String> {
        match dependency {
            Dependency::Path(path) => {
                let requested = directory.join(path).join("Cavo.toml");
                let path = self
                    .inputs
                    .canonical_manifest(&requested)
                    .map_err(|e| e.to_string())?;
                if boundary.is_some_and(|root| !path.starts_with(root)) {
                    return Err("a Git package path dependency escapes its pinned checkout".into());
                }
                Ok((path, None, boundary.map(Path::to_owned)))
            }
            Dependency::Git { url, revision } => {
                let path = git_checkout(&self.root, url, revision, self.offline)?;
                let manifest = path.join("Cavo.toml");
                self.inputs.watch_git_checkout(&path, &manifest);
                Ok((manifest, Some(format!("git:{url}#{revision}")), Some(path)))
            }
        }
    }
}

impl Graph {
    pub fn lock_text(&self) -> String {
        let mut packages: Vec<_> = self.packages.iter().collect();
        packages.sort_by_key(|p| &p.id);
        let mut output = format!(
            "{{\"schema\":1,\"compiler\":{},\"root\":{},\"packages\":[",
            json::quote(env!("CARGO_PKG_VERSION")),
            json::quote(&self.packages[self.root].id)
        );
        for (index, package) in packages.iter().enumerate() {
            if index > 0 {
                output.push(',');
            }
            let _ = write!(
                output,
                "{{\"id\":{},\"content\":{},\"dependencies\":{{",
                json::quote(&package.id),
                json::quote(&package.digest)
            );
            for (index, (alias, dependency)) in package.dependencies.iter().enumerate() {
                if index > 0 {
                    output.push(',');
                }
                let _ = write!(
                    output,
                    "{}:{}",
                    json::quote(alias),
                    json::quote(&self.packages[*dependency].id)
                );
            }
            output.push_str("}}");
        }
        output.push_str("]}\n");
        output
    }
}

pub(super) fn read_bounded(
    path: &Path,
    limit: usize,
    size_hint: Option<u64>,
) -> Result<String, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let read_limit = limit as u64 + 1;
    let mut text = String::new();
    if let Some(size) = size_hint {
        text.try_reserve_exact(size.min(read_limit) as usize)
            .map_err(|e| e.to_string())?;
    }
    // The file can change between the metadata lookup and the read.
    file.take(read_limit)
        .read_to_string(&mut text)
        .map_err(|e| e.to_string())?;
    if text.len() > limit {
        return Err(format!("{} exceeds its byte limit", path.display()));
    }
    Ok(text)
}

pub(super) fn content_digest(manifest: &str, sources: &[Source]) -> String {
    let mut hash = Sha256::default();
    hash.update(manifest.as_bytes());
    hash.update(&[0]);
    for source in sources {
        hash.update(source.name.as_bytes());
        hash.update(&[0]);
        hash.update(source.text.as_bytes());
        hash.update(&[0]);
    }
    hash.finish().to_string()
}

fn relative(root: &Path, target: &Path) -> String {
    let left: Vec<_> = root.components().collect();
    let right: Vec<_> = target.components().collect();
    let shared = left.iter().zip(&right).take_while(|(a, b)| a == b).count();
    let mut value = PathBuf::new();
    for _ in shared..left.len() {
        value.push("..");
    }
    for part in &right[shared..] {
        value.push(part.as_os_str());
    }
    if value.as_os_str().is_empty() {
        ".".into()
    } else {
        value.to_string_lossy().replace('\\', "/")
    }
}

fn git_checkout(root: &Path, url: &str, revision: &str, offline: bool) -> Result<PathBuf, String> {
    let identity = sha256(format!("{url}#{revision}").as_bytes()).to_string();
    let path = root.join("target/cavo/git").join(&identity[7..]);
    if !path.exists() {
        if offline {
            return Err("pinned Git dependency is absent from the offline package cache".into());
        }
        std::fs::create_dir_all(&path).map_err(|e| e.to_string())?;
        git(&path, &["init", "--quiet"])?;
        git(
            &path,
            &[
                "fetch",
                "--quiet",
                "--depth=1",
                "--no-tags",
                "--",
                url,
                revision,
            ],
        )?;
        git(&path, &["checkout", "--quiet", "--detach", "FETCH_HEAD"])?;
    }
    let actual = git(&path, &["rev-parse", "HEAD"])?;
    if actual.trim() != revision
        || !git(&path, &["status", "--porcelain", "--untracked-files=all"])?
            .trim()
            .is_empty()
    {
        return Err("pinned Git cache revision/content is not clean; refusing to reuse it".into());
    }
    path.canonicalize().map_err(|e| e.to_string())
}

fn git(directory: &Path, arguments: &[&str]) -> Result<String, String> {
    let result = Command::new("git")
        .current_dir(directory)
        .args([
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "protocol.file.allow=never",
            "-c",
            "core.autocrlf=false",
        ])
        .args(arguments)
        .env(
            "GIT_CONFIG_GLOBAL",
            if cfg!(windows) { "NUL" } else { "/dev/null" },
        )
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        .output()
        .map_err(|e| e.to_string())?;
    if !result.status.success() {
        return Err(format!(
            "pinned Git resolution failed: {}",
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    String::from_utf8(result.stdout).map_err(|e| e.to_string())
}
