use super::{Options, OsStr, OsString, Path, PathBuf, Write, io};
use std::{
    io::Read,
    process::{Command, Stdio},
};

const MAX_OUTPUT: u64 = 16 * 1024 * 1024;

pub(super) struct Clang {
    program: PathBuf,
    flags: Vec<OsString>,
    pub version: String,
}

impl Clang {
    pub fn find(options: &Options) -> io::Result<Self> {
        let program =
            crate::native::binding_clang(options.bin.clone()).map_err(io::Error::other)?;
        let version = bounded(Command::new(&program).arg("--version"))?;
        let mut flags = vec![
            format!("--target={}", options.target).into(),
            "-x".into(),
            "c".into(),
            "-std=c11".into(),
            "-fno-color-diagnostics".into(),
        ];
        if let Some(sysroot) = &options.sysroot {
            flags.extend(["--sysroot".into(), sysroot.as_os_str().into()]);
        }
        for include in &options.includes {
            flags.extend(["-I".into(), include.as_os_str().into()]);
        }
        Ok(Self {
            program,
            version: version.trim_end().into(),
            flags,
        })
    }

    pub fn probe(&self, extra: &[&str], header: &OsStr) -> io::Result<String> {
        bounded(
            Command::new(&self.program)
                .args(&self.flags)
                .args(extra)
                .arg("--")
                .arg(header),
        )
    }

    pub fn verify(&self, header: &Path, fixture: &str) -> io::Result<()> {
        let mut child = Command::new(&self.program)
            .args(&self.flags)
            .args(["-Werror", "-fsyntax-only", "-include"])
            .arg(header)
            .arg("-")
            .stdin(Stdio::piped())
            .spawn()?;
        let written = child
            .stdin
            .take()
            .expect("Clang stdin is piped")
            .write_all(fixture.as_bytes());
        let status = child.wait()?;
        if !status.success() {
            return Err(io::Error::other(
                "C ABI fixture failed target Clang verification",
            ));
        }
        written
    }
}

fn bounded(command: &mut Command) -> io::Result<String> {
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut bytes = Vec::new();
    let read = child
        .stdout
        .take()
        .expect("Clang stdout is piped")
        .take(MAX_OUTPUT + 1)
        .read_to_end(&mut bytes);
    if read.is_err() || bytes.len() as u64 > MAX_OUTPUT {
        let _ = child.kill();
    }
    let status = child.wait()?;
    read?;
    if bytes.len() as u64 > MAX_OUTPUT {
        return Err(io::Error::other(
            "Clang binding input exceeds the AST byte limit",
        ));
    }
    if !status.success() {
        return Err(io::Error::other("Clang rejected the C header"));
    }
    String::from_utf8(bytes).map_err(io::Error::other)
}
