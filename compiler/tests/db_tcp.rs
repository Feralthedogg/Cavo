//! Native TCP DB checks with a Cavo client and an independent wire peer.
#![cfg(unix)]

#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

use cavo_compiler::native::Optimization;
use std::{
    fs::{self, OpenOptions},
    io::{BufRead, BufReader, Read, Write},
    net::{Ipv4Addr, Shutdown, TcpStream},
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};
use support::Image;

const CLIENT: &str = include_str!("fixtures/db_tcp_client.cavo");
const SERVER: &str = include_str!("fixtures/db_tcp_server.cavo");
const SCAN_CLIENT: &str = include_str!("fixtures/db_tcp_scan.cavo");
const POINT_CLIENT: &str = include_str!("fixtures/db_tcp_point.cavo");
const IO_TIMEOUT: Duration = Duration::from_secs(5);
const REQUEST_TIMEOUT: Duration = Duration::from_secs(3);
const PEER_PROGRESS_TIMEOUT: Duration = Duration::from_millis(1200);
const REASSEMBLY_BYTES: usize = 4 * MAX_FRAME as usize;
const PARTIAL_CHUNK: usize = 64 * 1024;
const GET: u8 = 1;
const PUT: u8 = 2;
const DELETE: u8 = 3;
const BEGIN: u8 = 4;
const COMMIT: u8 = 5;
const ROLLBACK: u8 = 6;
const SCAN: u8 = 7;
const SCAN_STREAM: u8 = 8;
const GET_STREAM: u8 = 9;
const PUT_STREAM: u8 = 10;
const DELETE_STREAM: u8 = 11;
const UNIT: u8 = 128;
const MISSING: u8 = 129;
const VALUE: u8 = 130;
const STAMP: u8 = 131;
const REJECTED: u8 = 132;
const PAGE: u8 = 133;
const PAGE_STREAM: u8 = 134;
const CHUNK: u8 = 135;
const VALUE_STREAM: u8 = 136;
const MAX_FRAME: u32 = 1 << 20;
const MAX_POINT_BYTES: usize = 64 * MAX_FRAME as usize;
const WAL_EXTENDED_LENGTH: u32 = 1 << 31;
const DURABLE_KEY: &[u8] = &[0, 255, 129];
const ABANDONED_KEY: &[u8] = &[255, 0, 4];
const CONCURRENT_KEY: &[u8] = &[255, 7, 0];
const RETRY_KEY: &[u8] = &[0, 9, 255];

struct Server {
    child: Child,
    port: u16,
}

impl Server {
    fn start(binary: &Path, directory: Option<&Path>) -> Self {
        let mut command = Command::new(binary);
        command.args(directory);
        Self::launch(command)
    }

    fn launch(mut command: Command) -> Self {
        let child = command.stdout(Stdio::piped()).spawn().unwrap();
        let mut server = Self { child, port: 0 };
        let mut output = BufReader::new(server.child.stdout.take().unwrap());
        let (send, receive) = mpsc::sync_channel(1);
        thread::spawn(move || {
            let mut line = String::new();
            let ready = output.read_line(&mut line).map(|_| line);
            let _ = send.send(ready);
        });
        let ready = receive
            .recv_timeout(Duration::from_secs(30))
            .unwrap()
            .unwrap();
        server.port = ready
            .trim()
            .parse()
            .unwrap_or_else(|_| panic!("invalid server port: {ready:?}"));
        assert_ne!(server.port, 0);
        server
    }

    fn crash(mut self) {
        self.child.kill().unwrap();
        assert_eq!(self.child.wait().unwrap().signal(), Some(9));
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn header(tag: u8, body_len: u32) -> [u8; 9] {
    let mut header = *b"CDB1\0\0\0\0\0";
    header[4] = tag;
    header[5..].copy_from_slice(&body_len.to_le_bytes());
    header
}

struct Peer(TcpStream);

impl Peer {
    fn connect(port: u16) -> Self {
        let stream = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
        stream.set_read_timeout(Some(IO_TIMEOUT)).unwrap();
        stream.set_write_timeout(Some(IO_TIMEOUT)).unwrap();
        stream.set_nodelay(true).unwrap();
        Self(stream)
    }

    fn receive(&mut self) -> (u8, Vec<u8>) {
        let mut header = [0; 9];
        self.0.read_exact(&mut header).unwrap();
        assert_eq!(&header[..4], b"CDB1");
        let len = u32::from_le_bytes(header[5..].try_into().unwrap());
        assert!(len <= MAX_FRAME);
        let mut body = vec![0; len as usize];
        self.0.read_exact(&mut body).unwrap();
        (header[4], body)
    }

    fn send(&mut self, tag: u8, body: &[u8]) {
        assert!(body.len() <= MAX_FRAME as usize);
        self.0
            .write_all(&header(tag, body.len().try_into().unwrap()))
            .unwrap();
        self.0.write_all(body).unwrap();
    }

    fn request(&mut self, tag: u8, body: &[u8]) -> (u8, Vec<u8>) {
        self.send(tag, body);
        self.receive()
    }

    fn send_chunks(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(MAX_FRAME as usize) {
            self.send(CHUNK, chunk);
        }
    }

    fn key_request(&mut self, tag: u8, large_tag: u8, key: &[u8]) -> (u8, Vec<u8>) {
        if key.len() <= MAX_FRAME as usize {
            return self.request(tag, key);
        }
        self.send(large_tag, &u32::try_from(key.len()).unwrap().to_le_bytes());
        self.send_chunks(key);
        self.receive()
    }

    fn expect_get(&mut self, key: &[u8], expected: &[u8]) {
        let reply = self.key_request(GET, GET_STREAM, key);
        if expected.len() <= MAX_FRAME as usize {
            assert_eq!(reply, (VALUE, expected.to_vec()));
            return;
        }
        assert_eq!(
            reply,
            (
                VALUE_STREAM,
                u32::try_from(expected.len())
                    .unwrap()
                    .to_le_bytes()
                    .to_vec()
            )
        );
        for expected_chunk in expected.chunks(MAX_FRAME as usize) {
            let (tag, bytes) = self.receive();
            assert_eq!(tag, CHUNK);
            assert!(bytes == expected_chunk, "chunk bytes differ");
        }
    }

    fn put(&mut self, key: &[u8], value: &[u8]) -> (u8, Vec<u8>) {
        if 4 + key.len() + value.len() > MAX_FRAME as usize {
            self.send(PUT_STREAM, &put_lengths(key.len(), value.len()));
            self.send_chunks(key);
            self.send_chunks(value);
            return self.receive();
        }
        let mut body = Vec::with_capacity(4 + key.len() + value.len());
        body.extend_from_slice(&u32::try_from(key.len()).unwrap().to_le_bytes());
        body.extend_from_slice(key);
        body.extend_from_slice(value);
        self.request(PUT, &body)
    }

    fn begin(&mut self, version: u64) {
        assert_eq!(self.request(BEGIN, &[0]), stamp(version));
    }

    fn disconnect(&mut self, last_bytes: &[u8]) {
        self.0.write_all(last_bytes).unwrap();
        self.0.shutdown(Shutdown::Write).unwrap();
        assert_eq!(self.0.read(&mut [0]).unwrap(), 0);
    }

    fn expect_closed_within(&mut self, timeout: Duration) {
        self.0.set_read_timeout(Some(timeout)).unwrap();
        match self.0.read(&mut [0]) {
            Ok(0) => {}
            Err(error) if error.kind() == std::io::ErrorKind::ConnectionReset => {}
            reply => panic!("expected connection closure within {timeout:?}, got {reply:?}"),
        }
    }
}

fn stamp(version: u64) -> (u8, Vec<u8>) {
    (STAMP, version.to_le_bytes().to_vec())
}

fn put_lengths(key: usize, value: usize) -> [u8; 8] {
    let mut header = [0; 8];
    header[..4].copy_from_slice(&u32::try_from(key).unwrap().to_le_bytes());
    header[4..].copy_from_slice(&u32::try_from(value).unwrap().to_le_bytes());
    header
}

fn push_scan_field(body: &mut Vec<u8>, bytes: &[u8]) {
    body.extend_from_slice(&u32::try_from(bytes.len()).unwrap().to_le_bytes());
    body.extend_from_slice(bytes);
}

fn scan_prefix(prefix: &[u8], after: Option<&[u8]>) -> Vec<u8> {
    let mut body = 8u32.to_le_bytes().to_vec();
    body.push(if after.is_some() { 2 } else { 0 });
    push_scan_field(&mut body, prefix);
    if let Some(after) = after {
        push_scan_field(&mut body, after);
    }
    body
}

fn one_scan_row(key: &[u8], value: &[u8], version: u64, more: bool) -> (u8, Vec<u8>) {
    let mut body = vec![u8::from(more)];
    body.extend_from_slice(&1u32.to_le_bytes());
    body.extend_from_slice(&version.to_le_bytes());
    push_scan_field(&mut body, key);
    push_scan_field(&mut body, value);
    (PAGE, body)
}

fn scan_stream_start(key_len: usize, value_len: usize, version: u64, more: bool) -> (u8, Vec<u8>) {
    let mut body = vec![u8::from(more)];
    body.extend_from_slice(&version.to_le_bytes());
    body.extend_from_slice(&u32::try_from(key_len).unwrap().to_le_bytes());
    body.extend_from_slice(&u32::try_from(value_len).unwrap().to_le_bytes());
    (PAGE_STREAM, body)
}

fn durable_write(port: u16, value: &[u8]) {
    let mut writer = Peer::connect(port);
    let mut reader = Peer::connect(port);
    writer.begin(0);
    assert_eq!(writer.put(DURABLE_KEY, value), (UNIT, vec![]));
    assert_eq!(writer.request(GET, DURABLE_KEY), (VALUE, value.to_vec()));
    assert_eq!(
        writer.request(SCAN, &scan_prefix(DURABLE_KEY, None)),
        one_scan_row(DURABLE_KEY, value, 0, false)
    );
    assert_eq!(reader.request(GET, DURABLE_KEY), (MISSING, vec![]));
    assert_eq!(writer.request(COMMIT, &[]), stamp(1));
    assert_eq!(reader.request(GET, DURABLE_KEY), (VALUE, value.to_vec()));
}

fn disconnected_and_truncated_sessions_rollback(port: u16) {
    let mut reader = Peer::connect(port);
    // The last case interrupts a fragmented request with a COMMIT frame.
    let mut truncated = header(GET, 4).to_vec();
    truncated.push(42);
    let oversized = header(GET, MAX_FRAME + 1);
    let mut invalid_scan = header(SCAN, 9).to_vec();
    invalid_scan.extend_from_slice(&[1, 0, 0, 0, 0, 5, 0, 0, 0]);
    let mut invalid_continuation = header(SCAN_STREAM, 4).to_vec();
    invalid_continuation.extend_from_slice(&(MAX_FRAME + 1).to_le_bytes());
    invalid_continuation.extend_from_slice(&header(COMMIT, 0));
    for suffix in [
        &[][..],
        &truncated,
        &oversized,
        &invalid_scan,
        &invalid_continuation,
    ] {
        let mut writer = Peer::connect(port);
        writer.begin(1);
        assert_eq!(writer.put(ABANDONED_KEY, &[255, 0]), (UNIT, vec![]));
        writer.disconnect(suffix);
        // There is only one reader slot, so BEGIN also checks the old slot was freed.
        reader.begin(1);
        assert_eq!(reader.request(GET, ABANDONED_KEY), (MISSING, vec![]));
        assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
    }
}

fn transaction_input_is_bounded(port: u16) {
    let mut writer = Peer::connect(port);
    let value = vec![128; MAX_POINT_BYTES / 2];
    writer.begin(1);
    assert_eq!(writer.put(&[1], &value), (UNIT, vec![]));
    assert_eq!(
        writer.put(&[2], &value),
        (REJECTED, vec![4, 0, 0, 0, 0, 0, 0, 0, 0])
    );
    assert_eq!(writer.request(ROLLBACK, &[]), (UNIT, vec![]));
    assert_eq!(writer.request(GET, &[1]), (MISSING, vec![]));
}

fn disconnected_put_rolls_back(port: u16, directory: &Path, original: &[u8]) {
    let log = directory.join("cavodb.wal");
    let before = fs::metadata(&log).unwrap().len();
    let chunk = vec![255; MAX_FRAME as usize];
    for transactional in [false, true] {
        let mut writer = Peer::connect(port);
        if transactional {
            writer.begin(1);
            assert_eq!(writer.put(ABANDONED_KEY, &[0, 255]), (UNIT, vec![]));
        }
        writer.send(PUT_STREAM, &put_lengths(DURABLE_KEY.len(), 2 * chunk.len()));
        writer.send_chunks(DURABLE_KEY);
        writer.send(CHUNK, &chunk);
        let mut truncated = header(CHUNK, MAX_FRAME).to_vec();
        truncated.extend_from_slice(&[0, 128, 255]);
        writer.disconnect(&truncated);
    }

    let mut reader = Peer::connect(port);
    reader.begin(1);
    reader.expect_get(DURABLE_KEY, original);
    assert_eq!(reader.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
    assert_eq!(fs::metadata(log).unwrap().len(), before);
}

fn check_reassembly_refusal(port: u16, chunk: &[u8]) {
    let mut peer = Peer::connect(port);
    peer.send(GET_STREAM, &(3 * MAX_FRAME).to_le_bytes());
    for _ in 0..2 {
        peer.send(CHUNK, chunk);
    }
    // The existing stalled PUT has admitted one chunk and its key. The
    // third chunk cannot be charged once payload starts to arrive.
    peer.0.write_all(&header(CHUNK, MAX_FRAME)).unwrap();
    peer.0.write_all(&[0]).unwrap();
    peer.expect_closed_within(PEER_PROGRESS_TIMEOUT);
}

fn put_during_stalled_request(port: u16, original: &[u8], concurrent_value: &[u8]) {
    let mut snapshot = Peer::connect(port);
    snapshot.begin(1);
    snapshot.expect_get(DURABLE_KEY, original);
    let mut writer = Peer::connect(port);
    assert_eq!(writer.put(CONCURRENT_KEY, concurrent_value), stamp(2));
    assert_eq!(snapshot.request(GET, CONCURRENT_KEY), (MISSING, vec![]));
    assert_eq!(snapshot.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    assert_eq!(snapshot.request(ROLLBACK, &[]), (UNIT, vec![]));
}

fn start_fragmented_put(port: u16, version: u64, chunk: &[u8]) -> (Peer, Instant) {
    let mut slow = Peer::connect(port);
    slow.begin(version);
    assert_eq!(slow.put(ABANDONED_KEY, &[0, 128]), (UNIT, vec![]));

    let started = Instant::now();
    slow.send(PUT_STREAM, &put_lengths(DURABLE_KEY.len(), 2 * chunk.len()));
    slow.send_chunks(DURABLE_KEY);
    slow.0.write_all(&header(CHUNK, MAX_FRAME)).unwrap();
    slow.0.write_all(&chunk[..PARTIAL_CHUNK]).unwrap();
    (slow, started)
}

fn check_overlapping_put(port: u16, original: &[u8], concurrent_value: &[u8]) {
    let chunk = vec![255; MAX_FRAME as usize];
    let (mut slow, _) = start_fragmented_put(port, 1, &chunk);
    // Let the first worker read the descriptor and park in the value body.
    thread::sleep(Duration::from_millis(40));
    check_reassembly_refusal(port, &chunk);
    let mut declared = Peer::connect(port);
    declared.send(GET_STREAM, &(REASSEMBLY_BYTES as u32).to_le_bytes());
    declared.0.write_all(&header(CHUNK, MAX_FRAME)).unwrap();
    declared
        .0
        .set_read_timeout(Some(Duration::from_millis(100)))
        .unwrap();
    let error = declared.0.read(&mut [0]).unwrap_err();
    assert!(matches!(
        error.kind(),
        std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
    ));
    put_during_stalled_request(port, original, concurrent_value);
    drop(declared);

    // A successful response here proves the slow session was still live
    // when the other peer acknowledged its durable commit.
    slow.0.write_all(&chunk[PARTIAL_CHUNK..]).unwrap();
    slow.send(CHUNK, &chunk);
    assert_eq!(slow.receive(), (UNIT, vec![]));
    assert_eq!(slow.request(ROLLBACK, &[]), (UNIT, vec![]));
}

fn timeout_fragmented_put(port: u16, log: &Path) {
    let committed_len = fs::metadata(log).unwrap().len();
    let chunk = vec![255; MAX_FRAME as usize];
    let (mut slow, started) = start_fragmented_put(port, 2, &chunk);

    // Finish the first chunk late, then start a second chunk. The original
    // deadline must still close the socket while that second chunk is partial.
    let resume = started + Duration::from_millis(1750);
    thread::sleep(resume.saturating_duration_since(Instant::now()));
    slow.0.write_all(&chunk[PARTIAL_CHUNK..]).unwrap();
    slow.0.write_all(&header(CHUNK, MAX_FRAME)).unwrap();
    slow.0.write_all(&[0, 128, 255]).unwrap();
    slow.expect_closed_within(Duration::from_secs(2));
    assert_eq!(fs::metadata(log).unwrap().len(), committed_len);
}

fn recover_after_tcp_timeout(binary: &Path, directory: &Path) {
    fs::create_dir(directory).unwrap();
    let mut command = Command::new(binary);
    command.arg(directory).arg("overlap");
    let server = Server::launch(command);
    let original = &[128, 0, 255];
    let mut writer = Peer::connect(server.port);
    assert_eq!(writer.put(DURABLE_KEY, original), stamp(1));
    drop(writer);

    // The writer progresses while one request is partially charged and another
    // has declared the full budget without sending payload.
    let stalled_charge = 4 + DURABLE_KEY.len() + 2 * MAX_FRAME as usize;
    let mut concurrent = vec![128; REASSEMBLY_BYTES - stalled_charge - 4 - CONCURRENT_KEY.len()];
    concurrent[13] = 0;
    check_overlapping_put(server.port, original, &concurrent);
    server.crash();

    let mut command = Command::new(binary);
    command.arg(directory).arg("bounded");
    let server = Server::launch(command);
    timeout_fragmented_put(server.port, &directory.join("cavodb.wal"));

    let mut writer = Peer::connect(server.port);
    writer.expect_get(DURABLE_KEY, original);
    assert_eq!(writer.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    // This fragmented request fits only if all previous reservations were released.
    let mut retry = vec![255; REASSEMBLY_BYTES - 4 - RETRY_KEY.len()];
    retry[19] = 0;
    assert_eq!(writer.put(RETRY_KEY, &retry), stamp(3));
    server.crash();

    let recovered = Server::start(binary, Some(directory));
    let mut reader = Peer::connect(recovered.port);
    reader.begin(3);
    reader.expect_get(DURABLE_KEY, original);
    reader.expect_get(CONCURRENT_KEY, &concurrent);
    reader.expect_get(RETRY_KEY, &retry);
    assert_eq!(reader.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
}

fn slow_reply_reader_is_timed_out(binary: &Path) {
    let mut command = Command::new(binary);
    command.arg("--bounded-memory");
    let server = Server::launch(command);
    let mut slow = Peer::connect(server.port);
    slow.begin(1);
    assert_eq!(slow.put(ABANDONED_KEY, &[128, 0]), (UNIT, vec![]));

    let size = 16 * MAX_FRAME;
    assert_eq!(
        slow.request(GET, &[250]),
        (VALUE_STREAM, size.to_le_bytes().to_vec())
    );
    let read_after = Instant::now() + REQUEST_TIMEOUT + Duration::from_millis(150);
    let mut other = Peer::connect(server.port);
    other
        .0
        .set_read_timeout(Some(PEER_PROGRESS_TIMEOUT))
        .unwrap();
    assert_eq!(other.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    thread::sleep(read_after.saturating_duration_since(Instant::now()));

    let flushed = std::io::copy(&mut slow.0, &mut std::io::sink()).unwrap();
    assert!(
        flushed < u64::from(size) + 16 * 9,
        "the server sent the whole reply"
    );
    // The bounded in-memory fixture has one reader slot. BEGIN proves rollback released it.
    let mut reader = Peer::connect(server.port);
    reader.begin(1);
    assert_eq!(reader.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
}

fn recover_tcp_data(binary: &Path, directory: &Path, value: &[u8]) {
    let recovered = Server::start(binary, Some(directory));
    let mut reader = Peer::connect(recovered.port);
    let get = header(GET, DURABLE_KEY.len() as u32);
    reader.0.write_all(&get[..2]).unwrap();
    thread::sleep(Duration::from_millis(5));
    reader.0.write_all(&get[2..]).unwrap();
    reader.0.write_all(DURABLE_KEY).unwrap();
    assert_eq!(reader.receive(), (VALUE, value.to_vec()));
    assert_eq!(
        reader.request(SCAN, &scan_prefix(DURABLE_KEY, None)),
        one_scan_row(DURABLE_KEY, value, 1, false)
    );
    assert_eq!(reader.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    reader.begin(1);
    assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
    assert_eq!(reader.put(&[], &[]), stamp(2));
    scan_frame_limit(&mut reader);
}

fn scan_frame_limit(peer: &mut Peer) {
    let value = vec![255; MAX_FRAME as usize / 2];
    let prefix = [240];
    let first = [240, 0];
    let second = [240, 1];
    assert_eq!(peer.put(&first, &value), stamp(3));
    assert_eq!(peer.put(&second, &value), stamp(4));
    assert_eq!(
        peer.request(SCAN, &scan_prefix(&prefix, None)),
        one_scan_row(&first, &value, 3, true)
    );
    assert_eq!(
        peer.request(SCAN, &scan_prefix(&prefix, Some(&first))),
        one_scan_row(&second, &value, 4, false)
    );

    // One key byte and this value exactly fill a WAL record. The additional
    // scan metadata means the row is delivered as a fragmented page.
    let mut oversized_row = vec![128; MAX_FRAME as usize - 21];
    oversized_row[4096] = 0;
    let key = [241];
    assert_eq!(peer.put(&key, &oversized_row), stamp(5));
    assert_eq!(
        peer.request(SCAN, &scan_prefix(&key, None)),
        scan_stream_start(key.len(), oversized_row.len(), 5, false)
    );
    assert_eq!(peer.receive(), (CHUNK, key.to_vec()));
    assert_eq!(peer.receive(), (CHUNK, oversized_row.clone()));
    assert_eq!(peer.request(GET, &key), (VALUE, oversized_row));
}

fn scan_disconnect_rolls_back(binary: &Path) {
    let server = Server::start(binary, None);
    let mut client = Peer::connect(server.port);
    client.begin(1);
    assert_eq!(client.put(ABANDONED_KEY, &[0, 255]), (UNIT, vec![]));
    let key = [250];
    let length = 8 * MAX_FRAME as usize;
    assert_eq!(
        client.request(SCAN, &scan_prefix(&key, None)),
        scan_stream_start(key.len(), length, 1, false)
    );
    assert_eq!(client.receive(), (CHUNK, key.to_vec()));
    let (tag, first) = client.receive();
    assert_eq!(tag, CHUNK);
    assert_eq!(first.len(), MAX_FRAME as usize);
    assert!(first.iter().all(|&byte| byte == 128));
    // Seven value chunks remain when the peer closes both directions.
    client.0.shutdown(Shutdown::Both).unwrap();
    drop(client);

    let mut reader = Peer::connect(server.port);
    let deadline = Instant::now() + IO_TIMEOUT;
    loop {
        let reply = reader.request(BEGIN, &[0]);
        if reply == stamp(1) {
            break;
        }
        assert_eq!(reply, (REJECTED, vec![18, 0, 0, 0, 0, 0, 0, 0, 0]));
        assert!(Instant::now() < deadline, "reader slot was not released");
        thread::sleep(Duration::from_millis(5));
    }
    assert_eq!(reader.request(GET, ABANDONED_KEY), (MISSING, vec![]));
    assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
}

fn write_large_and_tear_next_record(
    binary: &Path,
    directory: &Path,
    key: &[u8],
    value: &[u8],
) -> u64 {
    let server = Server::start(binary, Some(directory));
    let mut writer = Peer::connect(server.port);
    writer.begin(0);
    assert_eq!(writer.put(key, value), (UNIT, vec![]));
    assert_eq!(writer.put(&[9], &[0, 128]), (UNIT, vec![]));
    assert_eq!(writer.request(COMMIT, &[]), stamp(1));
    server.crash();

    let path = directory.join("cavodb.wal");
    let mut file = OpenOptions::new()
        .read(true)
        .append(true)
        .open(path)
        .unwrap();
    let committed = file.metadata().unwrap().len();
    let mut header = [0; 12];
    file.read_exact(&mut header).unwrap();
    assert_eq!(&header[..8], b"CAVOWAL1");
    let length = u32::from_le_bytes(header[8..].try_into().unwrap());
    assert_ne!(length & WAL_EXTENDED_LENGTH, 0);
    assert!(length & !WAL_EXTENDED_LENGTH > MAX_FRAME);
    // Simulate an extended record whose payload was torn during a crash.
    file.write_all(&(WAL_EXTENDED_LENGTH | (MAX_FRAME + 1024)).to_le_bytes())
        .unwrap();
    file.write_all(&[0; 12]).unwrap();
    committed
}

fn verify_large_checkpoint(binary: &Path, directory: &Path, key: &[u8], value: &[u8]) {
    let mut command = Command::new(binary);
    command.arg(directory).arg("checkpoint");
    let server = Server::launch(command);
    let mut reader = Peer::connect(server.port);
    reader.expect_get(key, value);
    assert_eq!(fs::metadata(directory.join("cavodb.wal")).unwrap().len(), 8);
    assert!(
        fs::metadata(directory.join("cavodb.checkpoint"))
            .unwrap()
            .len()
            > u64::from(MAX_FRAME)
    );
}

fn recover_large_point_records(binary: &Path, directory: &Path) {
    fs::create_dir(directory).unwrap();
    let mut key = vec![255; MAX_FRAME as usize + 17];
    key[11] = 0;
    let mut value = vec![128; 2 * MAX_FRAME as usize + 31];
    value[MAX_FRAME as usize] = 0;
    let committed_len = write_large_and_tear_next_record(binary, directory, &key, &value);
    {
        let server = Server::start(binary, Some(directory));
        let mut reader = Peer::connect(server.port);
        reader.begin(1);
        reader.expect_get(&key, &value);
        reader.expect_get(&[9], &[0, 128]);
        assert_eq!(
            fs::metadata(directory.join("cavodb.wal")).unwrap().len(),
            committed_len
        );
        assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
    }

    verify_large_checkpoint(binary, directory, &key, &value);
    let server = Server::start(binary, Some(directory));
    let mut writer = Peer::connect(server.port);
    writer.expect_get(&key, &value);
    assert_eq!(writer.key_request(DELETE, DELETE_STREAM, &key), stamp(2));
    server.crash();

    let server = Server::start(binary, Some(directory));
    let mut reader = Peer::connect(server.port);
    reader.begin(2);
    assert_eq!(reader.key_request(GET, GET_STREAM, &key), (MISSING, vec![]));
    reader.expect_get(&[9], &[0, 128]);
    assert_eq!(reader.request(ROLLBACK, &[]), (UNIT, vec![]));
}

#[test]
fn tcp_fragmented_point_requests_preserve_bytes_and_mvcc() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(POINT_CLIENT, optimization) {
            image.run();
        }
    }
}

#[test]
fn tcp_scan_pages_keep_binary_order_snapshot_and_staged_writes() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(SCAN_CLIENT, optimization) {
            image.run();
        }
    }
}

#[test]
fn cavo_tcp_client_sessions_preserve_mvcc_and_shutdown_releases_readers() {
    let image = Image::new();
    if image.build(CLIENT, Optimization::O2) {
        image.run();
    }
}

#[test]
fn tcp_disconnect_rolls_back_and_acknowledged_commit_survives_process_kill() {
    let image = Image::new();
    if !image.build(SERVER, Optimization::O2) {
        return;
    }
    let binary: PathBuf = image.0.join("program");
    let directory = image.0.join("store");
    fs::create_dir(&directory).unwrap();
    let server = Server::start(&binary, Some(&directory));
    let mut value = vec![255; 8193];
    value[4096] = 0;
    durable_write(server.port, &value);
    disconnected_and_truncated_sessions_rollback(server.port);
    disconnected_put_rolls_back(server.port, &directory, &value);
    transaction_input_is_bounded(server.port);

    let mut open = Peer::connect(server.port);
    open.begin(1);
    assert_eq!(open.put(ABANDONED_KEY, &[128, 0]), (UNIT, vec![]));
    server.crash();

    recover_tcp_data(&binary, &directory, &value);
    scan_disconnect_rolls_back(&binary);
    recover_large_point_records(&binary, &image.0.join("point-store"));
    recover_after_tcp_timeout(&binary, &image.0.join("bounded-store"));
    slow_reply_reader_is_timed_out(&binary);
}
