#[path = "support/package_native.rs"]
mod package_native;
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

use package_native::build_package;
use std::{
    fs,
    path::PathBuf,
    process::{Child, Command, ExitStatus},
    time::{Duration, Instant},
};
use support::Image;

fn package_fixture(image: &Image, source: &str) -> PathBuf {
    fs::write(image.0.join("main.cavo"), source).unwrap();
    let manifest = concat!(
        "[package]\nname = \"http_stack_fixture\"\nversion = \"0.1.0\"\nedition = \"0.1\"\n",
        "sources = [\"main.cavo\"]\n"
    );
    let path = image.0.join("Cavo.toml");
    fs::write(&path, manifest).unwrap();
    path
}

fn wait(child: &mut Child) -> ExitStatus {
    wait_within(child, Duration::from_secs(30))
}

fn wait_within(child: &mut Child, timeout: Duration) -> ExitStatus {
    let deadline = Instant::now() + timeout;
    while Instant::now() < deadline {
        if let Some(status) = child.try_wait().unwrap() {
            return status;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    child.kill().unwrap();
    child.wait().unwrap();
    panic!("HTTP fixture did not exit in {timeout:?}");
}

#[test]
fn url_package() {
    let image = Image::new();
    let manifest = package_fixture(&image, include_str!("fixtures/http_stack/url.cavo"));
    let binary = image.0.join("program");
    if build_package(&manifest, &binary) {
        let status = wait(&mut Command::new(binary).spawn().unwrap());
        assert!(status.success(), "{status}");
    }
}

#[test]
fn http_protocol() {
    let image = Image::new();
    let manifest = package_fixture(&image, include_str!("fixtures/http_stack/protocol.cavo"));
    let binary = image.0.join("program");
    if build_package(&manifest, &binary) {
        let status = wait(&mut Command::new(binary).spawn().unwrap());
        assert!(status.success(), "{status}");
    }
}

#[test]
#[cfg(unix)]
fn http_service_client_server() {
    let image = Image::new();
    let manifest = package_fixture(&image, include_str!("fixtures/http_stack/service.cavo"));
    let binary = image.0.join("program");
    if build_package(&manifest, &binary) {
        let status = wait(&mut Command::new(binary).spawn().unwrap());
        assert!(status.success(), "{status}");
    }
}

#[cfg(unix)]
struct Running(Child);

#[cfg(unix)]
impl Drop for Running {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

#[cfg(unix)]
fn socket_reader(client: std::net::TcpStream) -> std::io::BufReader<std::net::TcpStream> {
    client.set_nonblocking(false).unwrap();
    client
        .set_read_timeout(Some(Duration::from_secs(4)))
        .unwrap();
    client
        .set_write_timeout(Some(Duration::from_secs(4)))
        .unwrap();
    std::io::BufReader::new(client)
}

#[cfg(unix)]
fn accept_peer(listener: &std::net::TcpListener) -> std::io::BufReader<std::net::TcpStream> {
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        match listener.accept() {
            Ok((stream, _)) => return socket_reader(stream),
            Err(error)
                if error.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < deadline =>
            {
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(error) => panic!("HTTP fixture did not connect: {error}"),
        }
    }
}

#[cfg(unix)]
fn expect_request(reader: &mut impl std::io::BufRead, expected: &str) {
    let mut line = String::new();
    reader.read_line(&mut line).unwrap();
    assert_eq!(line.trim_end(), expected);
    loop {
        line.clear();
        assert_ne!(reader.read_line(&mut line).unwrap(), 0);
        if line == "\r\n" {
            return;
        }
    }
}

#[cfg(unix)]
fn check_expired_slot_replacement(first: &std::net::TcpListener, second: &std::net::TcpListener) {
    use std::io::Write;

    let reply = b"HTTP/1.1 204 No Content\r\n\r\n";
    let mut occupied = accept_peer(first);
    expect_request(&mut occupied, "GET /warm-slot HTTP/1.1");
    occupied.get_mut().write_all(reply).unwrap();

    let mut replacement = accept_peer(second);
    expect_request(&mut replacement, "GET /replace-slot HTTP/1.1");
    replacement.get_mut().write_all(reply).unwrap();
    expect_request(&mut replacement, "GET /reuse-slot HTTP/1.1");
    replacement.get_mut().write_all(reply).unwrap();
}

#[test]
#[cfg(unix)]
fn http_client_redirect_reuse_and_stale_retry() {
    use std::io::Write;
    use std::net::{Ipv4Addr, Shutdown, TcpListener};

    let image = Image::new();
    let manifest = package_fixture(&image, include_str!("fixtures/http_stack/client.cavo"));
    let binary = image.0.join("program");
    if !build_package(&manifest, &binary) {
        return;
    }
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let replacement = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    replacement.set_nonblocking(true).unwrap();
    let port = replacement.local_addr().unwrap().port();
    let mut client = Running(
        Command::new(binary)
            .arg(format!("http://{}", listener.local_addr().unwrap()))
            .arg(format!("http://localhost:{port}"))
            .arg(format!("http://LOCALHOST:{port}"))
            .spawn()
            .unwrap(),
    );

    let mut first = accept_peer(&listener);
    expect_request(&mut first, "GET /redirect HTTP/1.1");
    first
        .get_mut()
        .write_all(
            b"HTTP/1.1 303 See Other\r\nLocation: /ready\r\nContent-Length: 8\r\n\r\nredirect",
        )
        .unwrap();
    expect_request(&mut first, "GET /ready HTTP/1.1");
    first
        .get_mut()
        .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
        .unwrap();
    first.get_ref().shutdown(Shutdown::Both).unwrap();
    drop(first);

    let mut retry = accept_peer(&listener);
    expect_request(&mut retry, "GET /recovered HTTP/1.1");
    retry
        .get_mut()
        .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
        .unwrap();
    retry.get_ref().shutdown(Shutdown::Both).unwrap();
    drop(retry);

    check_expired_slot_replacement(&listener, &replacement);
    let status = wait(&mut client.0);
    assert!(status.success(), "{status}");
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        std::io::ErrorKind::WouldBlock
    );
}

#[cfg(unix)]
fn demo_port(child: &mut Child) -> u16 {
    use std::io::{BufRead, BufReader};

    let stdout = child.stdout.take().unwrap();
    let (send, receive) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut line = String::new();
        let read = BufReader::new(stdout).read_line(&mut line);
        let _ = send.send((read, line));
    });
    let (read, line) = receive.recv_timeout(Duration::from_secs(15)).unwrap();
    assert_ne!(read.unwrap(), 0);
    line.trim().parse().unwrap()
}

#[cfg(unix)]
fn read_message(reader: &mut impl std::io::BufRead) -> (u16, Vec<u8>) {
    let mut line = String::new();
    reader.read_line(&mut line).unwrap();
    let status = line.split_whitespace().nth(1).unwrap().parse().unwrap();
    let mut length = 0;
    loop {
        line.clear();
        assert_ne!(reader.read_line(&mut line).unwrap(), 0);
        if line == "\r\n" {
            break;
        }
        if let Some(value) = line.strip_prefix("Content-Length: ") {
            length = value.trim().parse().unwrap();
        }
    }
    let mut body = vec![0; length];
    reader.read_exact(&mut body).unwrap();
    (status, body)
}

#[cfg(unix)]
fn check_body_rejections(port: u16) {
    use std::{
        io::{BufRead, Write},
        net::{Ipv4Addr, TcpStream},
    };

    let cases: &[(u16, &[u8])] = &[
        (404, b"PUT /unknown HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\nExpect: 100-continue\r\n\r\n"),
        (413, b"PUT /kv/large HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n800001\r\n"),
        (413, b"PUT /unknown HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n800001\r\n"),
    ];
    for &(status, request) in cases {
        let mut reader = socket_reader(TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap());
        reader.get_mut().write_all(request).unwrap();
        assert_eq!(read_message(&mut reader).0, status);
        assert!(reader.fill_buf().unwrap().is_empty());
    }
}

#[test]
#[cfg(unix)]
fn http_service_db_demo() {
    use std::io::Write;
    use std::net::{Ipv4Addr, TcpStream};
    use std::process::Stdio;

    let image = Image::new();
    let manifest = package_fixture(&image, include_str!("../../examples/http-db/main.cavo"));
    let binary = image.0.join("program");
    if !build_package(&manifest, &binary) {
        return;
    }
    let mut service = Running(
        Command::new(binary)
            .arg("0")
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let port = demo_port(&mut service.0);
    let client = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
    let mut reader = socket_reader(client);
    reader
        .get_mut()
        .write_all(b"PUT /kv/hello%00world HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\nExpect: 100-continue\r\n\r\n")
        .unwrap();
    assert_eq!(read_message(&mut reader), (100, vec![]));
    reader.get_mut().write_all(b"\0\xff\x80\n").unwrap();
    assert_eq!(read_message(&mut reader), (204, vec![]));
    reader
        .get_mut()
        .write_all(b"GET /kv/hello%00world HTTP/1.1\r\nHost: localhost\r\n\r\n")
        .unwrap();
    assert_eq!(read_message(&mut reader), (200, vec![0, 255, 128, 10]));
    check_body_rejections(port);
    assert!(
        Command::new("/bin/kill")
            .args(["-TERM", &service.0.id().to_string()])
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(
        wait_within(&mut service.0, Duration::from_secs(2)).code(),
        Some(0)
    );
}

#[test]
fn http_service_requires_finishing_writer() {
    let image = Image::new();
    let manifest = package_fixture(
        &image,
        "import std::http; void abandon(http::ResponseWriter writer) {} i32 main() { return 0; }",
    );
    let check = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .args(["check", "--offline", "--manifest-path"])
        .arg(manifest)
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&check.stderr);
    assert!(
        !check.status.success() && errors.contains("E-RESOURCE-FINISH"),
        "{errors}"
    );
}
