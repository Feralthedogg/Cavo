#![cfg(any(unix, windows))]

#[path = "support/package_native.rs"]
mod package_native;
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    net::{Ipv4Addr, TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    time::{Duration, Instant},
};
use support::Image;

struct Process(Child);

impl Process {
    fn spawn(command: &mut Command) -> Self {
        Self(command.spawn().unwrap())
    }

    fn wait(&mut self) -> ExitStatus {
        let end = Instant::now() + Duration::from_secs(12);
        loop {
            if let Some(status) = self.0.try_wait().unwrap() {
                return status;
            }
            assert!(Instant::now() < end, "TLS fixture timed out");
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    fn port(&mut self) -> u16 {
        let pipe = self.0.stdout.take().unwrap();
        let (send, receive) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut line = String::new();
            BufReader::new(pipe).read_line(&mut line).unwrap();
            let _ = send.send(line);
        });
        let line = receive
            .recv_timeout(Duration::from_secs(8))
            .expect("TLS fixture did not answer on startup");
        assert!(
            !line.is_empty(),
            "TLS fixture exited before announcing a listening port: {}",
            self.wait()
        );
        line.trim().parse().expect("invalid TLS fixture port")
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

fn openssl3() -> Option<PathBuf> {
    let explicit = std::env::var_os("CAVO_OPENSSL_BIN").map(PathBuf::from);
    explicit
        .into_iter()
        .chain([
            PathBuf::from("/opt/homebrew/opt/openssl@3/bin/openssl"),
            PathBuf::from("/usr/local/opt/openssl@3/bin/openssl"),
            PathBuf::from("openssl"),
        ])
        .find(|path| {
            Command::new(path)
                .arg("version")
                .output()
                .is_ok_and(|out| out.status.success() && out.stdout.starts_with(b"OpenSSL 3."))
        })
}

struct Certificate {
    chain: PathBuf,
    key: PathBuf,
}

fn certificate(openssl: &Path, image: &Image) -> Certificate {
    let cert = Certificate {
        chain: image.0.join("fixture.pem"),
        key: image.0.join("fixture.key"),
    };
    let output = Command::new(openssl)
        .args([
            "req",
            "-x509",
            "-newkey",
            "rsa:2048",
            "-nodes",
            "-days",
            "2",
            "-subj",
            "/CN=ignored.example",
            "-addext",
            "subjectAltName=DNS:localhost",
        ])
        .arg("-out")
        .arg(&cert.chain)
        .arg("-keyout")
        .arg(&cert.key)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    cert
}

fn fixture(image: &Image, binary: &Path) -> bool {
    let manifest = image.0.join("Cavo.toml");
    fs::write(
        image.0.join("main.cavo"),
        include_str!("fixtures/tls_stack.cavo"),
    )
    .unwrap();
    fs::write(
        &manifest,
        "[package]\nname = \"tls_fixture\"\nversion = \"0.1.0\"\nedition = \"0.1\"\n\
         sources = [\"main.cavo\"]\n",
    )
    .unwrap();
    package_native::build_package(&manifest, binary)
}

fn client(binary: &Path, url: &str, ca: &Path, expected: &str) -> Process {
    Process::spawn(
        Command::new(binary)
            .args(["get", url])
            .arg(ca)
            .arg(expected),
    )
}

fn assert_client(binary: &Path, url: &str, ca: &Path, expected: &str) {
    let status = client(binary, url, ca, expected).wait();
    assert!(status.success(), "{url} ({expected}): {status}");
}

fn check_default_trust(binary: &Path, url: &str, ca: &Path) {
    let mut child = Process::spawn(
        Command::new(binary)
            .args(["get", url, "-", "ok"])
            .env("SSL_CERT_FILE", ca),
    );
    assert!(child.wait().success());
}

fn openssl_peer(openssl: &Path, port: u16, ca: &Path, version: &str) -> Command {
    let mut command = Command::new(openssl);
    command
        .args(["s_client", "-connect", &format!("127.0.0.1:{port}")])
        .args([
            "-servername",
            "localhost",
            "-verify_hostname",
            "localhost",
            "-verify_return_error",
        ])
        .args(["-ign_eof", "-alpn", "http/1.1", version, "-CAfile"])
        .arg(ca)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

fn collect_peer(mut peer: Process) -> Vec<u8> {
    let status = peer.wait();
    let mut output = Vec::new();
    std::io::Read::read_to_end(&mut peer.0.stdout.take().unwrap(), &mut output).unwrap();
    let error = std::io::read_to_string(peer.0.stderr.take().unwrap()).unwrap();
    assert!(status.success(), "{status}: {error}");
    output
}

fn openssl_client(openssl: &Path, port: u16, ca: &Path, version: &str) {
    let mut peer = Process::spawn(&mut openssl_peer(openssl, port, ca, version));
    let mut input = peer.0.stdin.take().unwrap();
    input
        .write_all(b"GET /payload HTTP/1.1\r\nHost: localhost\r\n\r\n")
        .unwrap();
    std::thread::sleep(Duration::from_millis(250));
    input
        .write_all(b"GET /payload HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
        .unwrap();
    drop(input);
    let output = collect_peer(peer);
    assert!(
        output
            .split(|&byte| byte == b'\n')
            .any(|line| { line.strip_suffix(b"\r").unwrap_or(line) == b"ALPN protocol: http/1.1" })
    );
    assert_eq!(
        output
            .windows(8)
            .filter(|bytes| *bytes == b"\r\n\r\nA\0\xff\n")
            .count(),
        2
    );
}

fn check_oversize_close_alert(port: u16, ca: &Path) {
    let mut peer = Process::spawn(
        Command::new("python3")
            .args(["-c", OVERSIZE_PEER, &port.to_string()])
            .arg(ca),
    );
    assert!(peer.wait().success());
}

const OVERSIZE_PEER: &str = r#"
import socket, ssl, sys
ctx = ssl.create_default_context(cafile=sys.argv[2])
ctx.minimum_version = ssl.TLSVersion.TLSv1_3
ctx.set_alpn_protocols(['http/1.1'])
with socket.create_connection(('127.0.0.1', int(sys.argv[1])), timeout=6) as raw:
    with ctx.wrap_socket(raw, server_hostname='localhost', suppress_ragged_eofs=False) as conn:
        conn.sendall(b'PUT /collect HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n800001\r\n')
        with conn.makefile('rb') as reader:
            assert reader.readline() == b'HTTP/1.1 413 \r\n'
            headers = {}
            for line in reader:
                if line == b'\r\n':
                    break
                name, value = line.strip().split(b':', 1)
                headers[name.lower()] = value.strip()
            assert headers == {b'connection': b'close', b'content-length': b'0'}
            # An unauthenticated TCP EOF raises SSLEOFError here.
            assert reader.read(1) == b''
"#;

fn listener() -> TcpListener {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    listener
}

fn accept(listener: &TcpListener) -> TcpStream {
    let end = Instant::now() + Duration::from_secs(6);
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                stream.set_nonblocking(false).unwrap();
                stream
                    .set_read_timeout(Some(Duration::from_secs(4)))
                    .unwrap();
                stream
                    .set_write_timeout(Some(Duration::from_secs(4)))
                    .unwrap();
                return stream;
            }
            Err(error)
                if error.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < end =>
            {
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(error) => panic!("TLS fixture did not connect: {error}"),
        }
    }
}

fn check_handshake_deadline(binary: &Path, ca: &Path) {
    let silent = listener();
    // Use the address the peer bound so DNS and IPv6 fallback cannot consume
    // the budget before the TLS handshake begins.
    let url = format!("https://{}/", silent.local_addr().unwrap());
    let mut child = client(binary, &url, ca, "deadline");
    let mut peer = accept(&silent);
    let end = Instant::now() + Duration::from_secs(2);
    let mut record = [0];
    peer.read_exact(&mut record)
        .expect("expected a TLS ClientHello");
    assert_eq!(record, [22]); // TLS handshake record.
    assert!(child.wait().success());
    assert!(Instant::now() < end);
}

const OPENSSL_PEER: &str = r#"
import socket, ssl, sys
ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
ctx.minimum_version = ssl.TLSVersion.TLSv1_2
ctx.load_cert_chain(sys.argv[1], sys.argv[2])
ctx.set_alpn_protocols(['http/1.1'])
def name(sock, hostname, context):
    if hostname != 'localhost':
        return ssl.ALERT_DESCRIPTION_UNRECOGNIZED_NAME
ctx.set_servername_callback(name)
def request(sock, target):
    with sock.makefile('rb') as reader:
        assert reader.readline() == b'GET ' + target + b' HTTP/1.1\r\n'
        headers = []
        for line in reader:
            if line == b'\r\n':
                return headers
            headers.append(line)
        raise EOFError('incomplete HTTP fixture request')
with socket.create_server(('127.0.0.1', 0)) as listener:
    listener.settimeout(6)
    port = listener.getsockname()[1]
    print(port, flush=True)
    plain, _ = listener.accept()
    with plain:
        plain.settimeout(6)
        assert b'Authorization: fixture\r\n' in request(plain, b'/upgrade')
        plain.sendall(b'HTTP/1.1 303\r\nContent-Length: 1\r\nLocation: ' +
                      f'https://localhost:{port}/records'.encode() + b'\r\n\r\nX')
        raw, _ = listener.accept()
        raw.settimeout(6)
        with ctx.wrap_socket(raw, server_side=True) as conn:
            assert conn.selected_alpn_protocol() == 'http/1.1'
            assert b'Authorization: fixture\r\n' not in request(conn, b'/records')
            conn.sendall(b'HTTP/1.1 200\r\nContent-Length: 80000\r\nConnection: close\r\n\r\n')
            conn.sendall(b'A\x00\xff\n' * 20000)
"#;

fn check_same_address_redirect(binary: &Path, cert: &Certificate) {
    let mut server = Process::spawn(
        Command::new("python3")
            .args(["-c", OPENSSL_PEER])
            .arg(&cert.chain)
            .arg(&cert.key)
            .stdout(Stdio::piped()),
    );
    let url = format!("http://localhost:{}/upgrade", server.port());
    assert_client(binary, &url, &cert.chain, "large");
    assert!(server.wait().success());
}

#[test]
fn https_loopback_with_managed_io() {
    let image = Image::new();
    let binary = image
        .0
        .join(format!("program{}", std::env::consts::EXE_SUFFIX));
    if !fixture(&image, &binary) {
        return;
    }
    let Some(openssl) = openssl3() else {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none(),
            "OpenSSL 3 is required"
        );
        return;
    };
    let cert = certificate(&openssl, &image);
    let mut server = serve(&binary, &cert);
    let port = server.port();
    let https = format!("https://localhost:{port}");
    openssl_client(&openssl, port, &cert.chain, "-tls1_2");
    openssl_client(&openssl, port, &cert.chain, "-tls1_3");
    assert_client(&binary, &format!("{https}/payload"), &cert.chain, "ok");
    assert_client(
        &binary,
        &format!("https://127.0.0.1:{port}/"),
        &cert.chain,
        "certificate",
    );
    check_handshake_deadline(&binary, &cert.chain);
    if cfg!(unix) {
        check_unix_paths(&binary, &cert, port, &server);
    } else {
        assert_client(&binary, &format!("{https}/stop"), &cert.chain, "ok");
    }
    assert!(server.wait().success());
}

fn serve(binary: &Path, cert: &Certificate) -> Process {
    Process::spawn(
        Command::new(binary)
            .arg(if cfg!(windows) {
                "serve-loopback"
            } else {
                "serve"
            })
            .arg(&cert.chain)
            .arg(&cert.key)
            .stdout(Stdio::piped()),
    )
}

fn check_fatal_handshake_alert(port: u16) {
    use std::io::Read;
    let mut stream = std::net::TcpStream::connect(("127.0.0.1", port)).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(3)))
        .unwrap();
    // A handshake record whose first message cannot start a TLS session.
    stream.write_all(&[22, 3, 3, 0, 4, 255, 0, 0, 0]).unwrap();
    let mut alert = [0; 7];
    stream.read_exact(&mut alert).unwrap();
    assert_eq!(alert[0], 21, "{alert:?}");
    assert_eq!(&alert[3..6], &[0, 2, 2], "{alert:?}");
}

fn check_unix_paths(binary: &Path, cert: &Certificate, port: u16, server: &Process) {
    let https = format!("https://localhost:{port}");
    check_fatal_handshake_alert(port);
    check_oversize_close_alert(port, &cert.chain);
    check_default_trust(binary, &format!("{https}/payload"), &cert.chain);
    assert_client(
        binary,
        &format!("{https}/payload"),
        Path::new("-"),
        "certificate",
    );
    assert_client(
        binary,
        &format!("{https}/downgrade"),
        &cert.chain,
        "downgrade",
    );
    check_same_address_redirect(binary, cert);
    let signal = Command::new("/bin/kill")
        .args(["-TERM", &server.0.id().to_string()])
        .status()
        .unwrap();
    assert!(signal.success());
}
