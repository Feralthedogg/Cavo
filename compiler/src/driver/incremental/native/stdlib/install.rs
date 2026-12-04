//! Publish a complete release bundle under its compiler revision. Projects
//! validate the same actions and object contents when importing from an SDK.
use super::{Library, Store, build_unit, import, interface_key, local};
use crate::{external::Digest, native::Compiler};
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
                build_unit(store, &session, library, core.as_ref())?;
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
