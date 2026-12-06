//! Publish a complete release bundle under its compiler revision. Projects
//! validate the same actions and object contents when importing from an SDK.
use super::{Library, Store, build_unit, import, interface_key, local};
use crate::{external::Digest, native::Compiler, stdlib::interface::Interface};
use std::{
    fs,
    path::{Path, PathBuf},
};

pub(super) fn revision(directory: &Path) -> PathBuf {
    let key = interface_key(Library::Core).to_string();
    directory.join(&key["sha256:".len()..])
}

pub(super) fn target(revision: &Path, toolchain: Digest) -> PathBuf {
    revision.join(&toolchain.to_string()["sha256:".len()..])
}

/// Source proofs are keyed by the compiler and its embedded sources. Their
/// native objects and actions have a separate toolchain and runtime key.
pub(in crate::driver::incremental) fn source_interfaces(
    directory: &Path,
    project: &Path,
) -> Vec<Interface> {
    let mut interfaces = Library::ALL.map(|library| super::cached(directory, library));
    if interfaces.iter().any(Option::is_none) {
        if let Some(donor) = std::env::var_os("CAVO_PREBUILT_STD") {
            read_source_bundle(&PathBuf::from(donor), &mut interfaces);
        } else {
            let sdk = std::env::var_os("CAVO_LLAM_SDK").map_or_else(
                || {
                    project
                        .join("target/cavo-native-sdk")
                        .join(crate::native::LLAM_SDK_DIRECTORY)
                },
                PathBuf::from,
            );
            for bundle in installed_source_bundles(&sdk.join("lib/cavo/std")) {
                read_source_bundle(&bundle, &mut interfaces);
                if interfaces.iter().all(Option::is_some) {
                    break;
                }
            }
        }
    }
    interfaces.into_iter().flatten().collect()
}

fn installed_source_bundles(root: &Path) -> Vec<PathBuf> {
    if !root.is_dir() {
        return Vec::new();
    }
    let revision = revision(root);
    let mut bundles: Vec<_> = fs::read_dir(&revision)
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .filter(|entry| {
            entry.file_type().is_ok_and(|kind| kind.is_dir())
                && entry.file_name().to_str().is_some_and(|name| {
                    name.len() == 64 && name.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                })
        })
        .map(|entry| entry.path())
        .collect();
    bundles.sort_unstable();
    bundles.push(revision);
    bundles.push(root.to_owned());
    bundles
}

fn read_source_bundle(bundle: &Path, interfaces: &mut [Option<Interface>]) {
    let directory = bundle.join("incremental");
    for (library, slot) in Library::ALL.into_iter().zip(interfaces) {
        if slot.is_none() {
            *slot = super::cached(&directory, library);
            if slot.is_some() && crate::build_cache::trace() {
                eprintln!("cavo cache: {} source interface imported", library.name());
            }
        }
    }
}

pub(in crate::driver) fn prebuild(compiler: &Compiler, sdk: &Path) -> Result<PathBuf, String> {
    let toolchain = compiler
        .standard_cache_identity()
        .ok_or("cannot identify the native SDK and toolchain")?;
    let directory = revision(&sdk.join("lib/cavo/std"));
    fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
    let destination = target(&directory, toolchain);
    let donor = std::env::var_os("CAVO_PREBUILT_STD").map(PathBuf::from);
    let populate = |path: &Path, build: bool| -> Result<(), String> {
        let interfaces = path.join("incremental");
        let objects = path.join("deps");
        if build {
            fs::create_dir(&interfaces)
                .and_then(|()| fs::create_dir(&objects))
                .map_err(|e| e.to_string())?;
        }
        let store = Store {
            compiler,
            interfaces: &interfaces,
            toolchain,
        };
        // Tool scratch must remain outside the bundle and can be writable
        // even when the already published revision is read-only.
        let session = compiler
            .package_session(&objects, toolchain, &directory.join("standard"))
            .map_err(|e| e.to_string())?;
        let mut core = None;
        for library in Library::ALL {
            if build
                && donor
                    .as_ref()
                    .and_then(|dir| import(store, &session, library, core.as_ref(), dir, true))
                    .is_none()
            {
                build_unit(store, &session, library, core.as_ref())
                    .map_err(|error| error.to_string())?;
            }
            let unit = local(store, &session, library, core.as_ref(), None).ok_or_else(|| {
                format!("invalid installed {} in {}", library.name(), path.display())
            })?;
            if library == Library::Core {
                core = Some(unit.interface);
            }
        }
        Ok(())
    };
    if !destination.exists() {
        crate::native::PackageSession::publish_bundle(&destination, |path| populate(path, true))?;
    }
    populate(&destination, false)?;
    Ok(destination)
}
