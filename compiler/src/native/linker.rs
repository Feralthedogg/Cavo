use super::{Error, LLVM_VERSION, failure, tools};
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Lto {
    #[default]
    Off,
    Full,
    Thin,
}

impl Lto {
    pub(super) fn pipeline(self) -> &'static str {
        match self {
            Self::Off => "default",
            Self::Full => "lto",
            Self::Thin => "thinlto",
        }
    }

    fn clang_flag(self) -> Option<&'static str> {
        match self {
            Self::Off => None,
            Self::Full => Some("-flto=full"),
            Self::Thin => Some("-flto=thin"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct LinkOptimization {
    pub lto: Lto,
    pub safe_icf: bool,
}

impl LinkOptimization {
    pub(crate) fn enabled(self) -> bool {
        self.lto != Lto::Off || self.safe_icf
    }
}

pub(super) struct Linker {
    pub options: LinkOptimization,
    executable: PathBuf,
}

impl Linker {
    pub fn resolve(
        bin: &Path,
        target: &str,
        options: LinkOptimization,
    ) -> Result<Option<Self>, Error> {
        if !options.enabled() {
            return Ok(None);
        }
        let name = if target.contains("apple") {
            "ld64.lld"
        } else if target.contains("linux") {
            "ld.lld"
        } else {
            return Err(failure(
                "E-NATIVE-LINKER",
                "link optimizations require Mach-O or ELF LLD",
            ));
        };
        let search = std::env::var_os("PATH").unwrap_or_default();
        let candidates = std::iter::once(bin.join(name))
            .chain(std::env::split_paths(&search).map(|directory| directory.join(name)));
        for path in candidates.filter(|path| path.is_file()) {
            // LLD chooses its dialect from the executable basename. Preserve
            // the ld.lld/ld64.lld symlink, including in the absolute path.
            let Ok(executable) = std::path::absolute(path) else {
                continue;
            };
            let version = tools::run(&executable, ["--version".into()], false);
            if version.is_ok_and(|version| {
                version
                    .split_ascii_whitespace()
                    .any(|word| word == LLVM_VERSION)
            }) {
                return Ok(Some(Self {
                    options,
                    executable,
                }));
            }
        }
        Err(failure(
            "E-NATIVE-LINKER",
            format!("{name} must match LLVM {LLVM_VERSION}"),
        ))
    }

    pub fn add_c_flags(&self, args: &mut Vec<OsString>) {
        args.extend(self.options.lto.clang_flag().map(OsString::from));
        if self.options.safe_icf {
            args.extend(["-ffunction-sections".into(), "-faddrsig".into()]);
        }
    }

    pub fn add_link_flags(&self, args: &mut Vec<OsString>) {
        let mut driver_arg = OsString::from("--ld-path=");
        driver_arg.push(&self.executable);
        args.push(driver_arg);
        if self.options.safe_icf {
            args.push("-Wl,--icf=safe".into());
        }
    }
}
