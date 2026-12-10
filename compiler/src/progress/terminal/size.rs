use std::env;

pub(in crate::progress) fn columns() -> usize {
    let configured = env::var("COLUMNS")
        .ok()
        .and_then(|text| text.parse().ok())
        .filter(|&columns| columns > 1);
    configured.or_else(tty_columns).unwrap_or(60).clamp(2, 160) - 1
}

#[cfg(unix)]
fn tty_columns() -> Option<usize> {
    use std::{
        io,
        os::fd::AsFd,
        process::{Command, Stdio},
    };

    // Query the same terminal the progress line uses, including when stdout is piped.
    let tty = io::stderr().as_fd().try_clone_to_owned().ok()?;
    let size = Command::new("/bin/stty")
        .arg("size")
        .stdin(Stdio::from(tty))
        .output()
        .ok()?;
    if !size.status.success() {
        return None;
    }
    std::str::from_utf8(&size.stdout)
        .ok()?
        .split_whitespace()
        .nth(1)?
        .parse()
        .ok()
        .filter(|&columns| columns > 1)
}

#[cfg(not(unix))]
fn tty_columns() -> Option<usize> {
    None
}
