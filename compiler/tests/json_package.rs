#[path = "support/package_native.rs"]
mod package_native;
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

use std::{
    fs,
    path::PathBuf,
    process::{Child, Command, ExitStatus},
    time::{Duration, Instant},
};
use support::Image;

fn fixture(image: &Image, source: &str) -> PathBuf {
    let manifest = concat!(
        "[package]\nname = \"json_fixture\"\nversion = \"0.1.0\"\nedition = \"0.1\"\n",
        "sources = [\"main.cavo\"]\n"
    );
    let path = image.0.join("Cavo.toml");
    fs::write(image.0.join("main.cavo"), source).unwrap();
    fs::write(&path, manifest).unwrap();
    path
}

struct Process(Child);

impl Process {
    fn wait(&mut self) -> ExitStatus {
        let deadline = Instant::now() + Duration::from_secs(12);
        loop {
            if let Some(status) = self.0.try_wait().unwrap() {
                return status;
            }
            assert!(Instant::now() < deadline, "JSON fixture timed out");
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

#[test]
fn native_json_codec() {
    let image = Image::new();
    let manifest = fixture(&image, include_str!("fixtures/json_package.cavo"));
    let binary = image.0.join("program");
    if package_native::build_package(&manifest, &binary) {
        let status = Process(Command::new(binary).spawn().unwrap()).wait();
        assert!(status.success(), "{status}");
    }
}

#[cfg(unix)]
#[test]
fn native_json_lines_normalizes_records_before_eof() {
    use std::io::{BufRead, BufReader, Write};
    use std::process::Stdio;

    let image = Image::new();
    let manifest = fixture(&image, include_str!("../../examples/json-lines/main.cavo"));
    let binary = image.0.join("program");
    if !package_native::build_package(&manifest, &binary) {
        return;
    }
    let mut process = Process(
        Command::new(binary)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut input = process.0.stdin.take().unwrap();
    let pipe = process.0.stdout.take().unwrap();
    let (send, receive) = std::sync::mpsc::channel();
    let reader = std::thread::spawn(move || {
        for line in BufReader::new(pipe).lines() {
            if send.send(line.unwrap()).is_err() {
                break;
            }
        }
    });
    let read = || receive.recv_timeout(Duration::from_secs(6)).unwrap();
    writeln!(input, r#" {{ "n" : 10000000000000000001 }} "#).unwrap();
    assert_eq!(read(), r#"{"n":10000000000000000001}"#);
    let cross_buffer = format!("\"{}😃\"", "x".repeat(4100));
    writeln!(input, "{cross_buffer}").unwrap();
    assert_eq!(read(), cross_buffer);
    input.write_all(b"[1, ]\n").unwrap();
    drop(input);
    assert_eq!(process.wait().code(), Some(2));
    reader.join().unwrap();
}

#[cfg(unix)]
mod rest {
    use super::*;
    use std::{
        io::{BufRead, BufReader, Read, Write},
        net::{Ipv4Addr, TcpStream},
        process::Stdio,
    };

    fn connect(server: &mut Process) -> BufReader<TcpStream> {
        let pipe = server.0.stdout.take().unwrap();
        let (send, receive) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut line = String::new();
            BufReader::new(pipe).read_line(&mut line).unwrap();
            let _ = send.send(line);
        });
        let port: u16 = receive
            .recv_timeout(Duration::from_secs(6))
            .expect("JSON example did not announce a port")
            .trim()
            .parse()
            .unwrap();
        let stream = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        stream
            .set_write_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        BufReader::new(stream)
    }

    fn exchange(
        stream: &mut BufReader<TcpStream>,
        method: &str,
        id: &str,
        body: &str,
        status: u16,
    ) -> String {
        write!(
            stream.get_mut(),
            "{method} /items/{id} HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        )
        .unwrap();
        let mut line = String::new();
        stream.read_line(&mut line).unwrap();
        assert!(line.starts_with(&format!("HTTP/1.1 {status} ")), "{line:?}");
        let mut length = 0;
        let mut json_type = false;
        loop {
            line.clear();
            assert_ne!(stream.read_line(&mut line).unwrap(), 0);
            if line == "\r\n" {
                break;
            }
            let (name, value) = line.split_once(':').unwrap();
            if name.eq_ignore_ascii_case("content-length") {
                length = value.trim().parse().unwrap();
            }
            if name.eq_ignore_ascii_case("content-type") {
                json_type = value.trim() == "application/json";
            }
        }
        assert_eq!(json_type, status != 204);
        let mut bytes = vec![0; length];
        stream.read_exact(&mut bytes).unwrap();
        String::from_utf8(bytes).unwrap()
    }

    fn check_routes(mut stream: BufReader<TcpStream>) {
        let id = "record_42";
        let body = r#" { "id":18446744073709551617, "message":"\uD83D\uDE03" } "#;
        let stored = r#"{"id":18446744073709551617,"message":"😃"}"#;
        assert_eq!(exchange(&mut stream, "PUT", id, body, 204), "");
        assert_eq!(exchange(&mut stream, "GET", id, "", 200), stored);
        assert_eq!(
            exchange(&mut stream, "PUT", id, r#"{"a":1,"\u0061":2}"#, 400),
            r#"{"error":"invalid JSON"}"#
        );
        assert_eq!(exchange(&mut stream, "GET", id, "", 200), stored);
        assert_eq!(
            exchange(&mut stream, "GET", "bad%2Fid", "", 400),
            r#"{"error":"invalid item ID"}"#
        );
        assert_eq!(exchange(&mut stream, "DELETE", id, "", 204), "");
        assert_eq!(
            exchange(&mut stream, "GET", id, "", 404),
            r#"{"error":"missing item"}"#
        );
    }

    #[test]
    fn native_json_rest() {
        let image = Image::new();
        let manifest = fixture(&image, include_str!("../../examples/json-db/main.cavo"));
        let binary = image.0.join("program");
        if !package_native::build_package(&manifest, &binary) {
            return;
        }
        let mut server = Process(
            Command::new(binary)
                .arg("0")
                .stdout(Stdio::piped())
                .spawn()
                .unwrap(),
        );
        check_routes(connect(&mut server));
        let status = Command::new("/bin/kill")
            .args(["-TERM", &server.0.id().to_string()])
            .status()
            .unwrap();
        assert!(status.success() && server.wait().success());
    }
}
