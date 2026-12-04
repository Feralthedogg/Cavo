use cavo_compiler::native::Optimization;
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;
use support::Image;

#[test]
fn arena_strings_disjoint_indices_and_registered_storage_execute_natively() {
    let source = r#"
        import std::arena;
        import std::ffi;
        import std::net;
        import std::time;

        Result<bool, AllocError> arena_check() {
            auto owners = arena::Arena::<Box<i32>>::new()?;
            auto other = arena::Arena::<Box<i32>>::new()?;
            auto old = owners.insert(Box::new(5)?)?;
            auto same_slot = other.insert(Box::new(19)?)?;
            if (other.get(&old).is_some() || owners.get(&same_slot).is_some()) {
                return Result::Ok(false);
            }
            auto removed = owners.remove(&old);
            if (removed.is_none() || owners.remove(&old).is_some()) { return Result::Ok(false); }
            auto handle = owners.insert(Box::new(10)?)?;
            if (owners.get(&old).is_some()) { return Result::Ok(false); }
            match (owners.get_mut(&handle)) {
                Option::Some(value) => { *value.get_mut() += 32; },
                Option::None => { return Result::Ok(false); },
            };
            auto copied = handle.clone();
            return Result::Ok(match (owners.get(&copied)) {
                Option::Some(value) => *value.get() == 42,
                Option::None => false,
            });
        }
        bool disjoint(usize first, usize second) {
            i32[3] values = [1, 2, 3];
            match (slice::get_disjoint_mut(&mut values, first, second)) {
                Option::Some(pair) => { *pair.lower += 90; *pair.upper += 40; },
                Option::None => { return false; },
            };
            return values[2] == 43 && values[0] == 91
                && slice::get_disjoint_mut(&mut values, first, first).is_none()
                && slice::get_disjoint_mut(&mut values, first, 3).is_none();
        }
        Result<bool, ffi::CStringError> c_strings() {
            auto owned = ffi::CString::from_bytes(&[255u8, 128])?;
            auto borrowed = owned.as_c_str();
            u8[1] empty = [0u8];
            u8[1] unterminated = [1u8];
            u8[3] interior = [1u8, 0, 0];
            auto explicit = ffi::CStr::from_bytes_with_nul(&empty)?;
            return Result::Ok(slice::eq_bytes(borrowed.as_bytes_with_nul(), &[255u8, 128, 0])
                && slice::len(explicit.as_bytes_with_nul()) == 1
                && ffi::CString::from_bytes(&[1u8, 0]).is_err()
                && ffi::CStr::from_bytes_with_nul(&unterminated).is_err()
                && ffi::CStr::from_bytes_with_nul(&interior).is_err());
        }
        Result<bool, io::Error> register_storage() {
            auto bytes = Vec::<u8>::new();
            if (std::vec::extend_bytes(&mut bytes, &[0u8, 0, 0], 0, 3).is_err()) {
                return Result::Ok(false);
            }
            auto buffer = io::RegisteredBuffer::register(move bytes);
            auto listener = net::TcpListener::bind_loopback(0)?;
            auto peer = net::TcpStream::connect_loopback(listener.local_port()?)?;
            auto stream = listener.accept()?;
            auto deadline = time::Deadline::after(time::Duration::from_nanos(20000000));
            if (deadline.is_none()) { return Result::Ok(false); }
            match (stream.read_registered(&mut buffer, deadline)) {
                Result::Err(error) if (error.written == 0 && net::is_timeout(error)) => {},
                _ => { return Result::Ok(false); },
            };
            peer.write_all(&[0u8, 255, 128])?;
            if (stream.read_registered(&mut buffer, Option::None)? != 3) { return Result::Ok(false); }
            if (stream.write_registered(&buffer, Option::None)? != 3) { return Result::Ok(false); }
            u8[3] received = [0; 3];
            peer.read_exact(&mut received, Option::None)?;
            auto recovered = buffer.unregister();
            return Result::Ok(slice::eq_bytes(&received, recovered.as_slice()) && received[1] == 255);
        }
        i32 main() {
            if (!match (arena_check()) { Result::Ok(true) => true, _ => false }) { return 41; }
            if (!disjoint(2, 0)) { return 42; }
            if (!match (c_strings()) { Result::Ok(true) => true, _ => false }) { return 43; }
            if (!match (register_storage()) { Result::Ok(true) => true, _ => false }) { return 44; }
            return 0;
        }
    "#;
    let image = Image::new();
    if image.build(source, Optimization::O2) {
        image.run();
    }
}

#[test]
fn datagrams_keep_boundaries_empty_messages_and_ipv4_ipv6_peers() {
    let source = r#"
        import std::net;
        Result<bool, io::Error> exchange(bool ipv6) {
            u8[4] v4 = [127, 0, 0, 1];
            u8[16] v6 = [0; 16];
            v6[15] = 1;
            auto local = if (ipv6) { net::SocketAddr::V6(v6, 0, 0) } else { net::SocketAddr::V4(v4, 0) };
            auto receiver = net::UdpSocket::bind(local)?;
            auto sender = net::UdpSocket::bind(local)?;
            u16 sender_port = sender.local_port()?;
            u16 receiver_port = receiver.local_port()?;
            auto destination = if (ipv6) {
                net::SocketAddr::V6(v6, receiver_port, 0)
            } else { net::SocketAddr::V4(v4, receiver_port) };
            sender.send_to(&[0u8, 128, 255], destination)?;
            sender.send_to(std::str::as_bytes(""), destination)?;
            u8[8] data = [0; 8];
            auto first = receiver.recv_from(&mut data)?;
            if (first.received != 3 || data[1] != 128 || data[2] != 255) { return Result::Ok(false); }
            bool matches = match (first.peer) {
                net::SocketAddr::V4(ip, port) => !ipv6 && port == sender_port && slice::eq_bytes(&ip, &v4),
                net::SocketAddr::V6(ip, port, scope_id) =>
                    ipv6 && port == sender_port && scope_id == 0 && slice::eq_bytes(&ip, &v6),
            };
            auto second = receiver.recv_from(&mut data)?;
            sender.close()?;
            receiver.close()?;
            return Result::Ok(matches && second.received == 0);
        }
        i32 main() {
            if (!match (exchange(false)) { Result::Ok(true) => true, _ => false }) { return 41; }
            return match (exchange(true)) { Result::Ok(true) => 0, _ => 42 };
        }
    "#;
    let image = Image::new();
    if image.build(source, Optimization::O2) {
        image.run();
    }
}

#[test]
fn c_str_raw_address_is_available_in_a_thread_bound_native_caller() {
    let source = r#"
        import std::ffi;
        @thread_bound i32 main() {
            u8[2] bytes = [65u8, 0];
            return match (ffi::CStr::from_bytes_with_nul(&bytes)) {
                Result::Ok(value) => {
                    ptr<const u8> address = value.as_ptr();
                    0
                },
                Result::Err(_) => 1,
            };
        }
    "#;
    let image = Image::new();
    if image.build(source, Optimization::O2) {
        image.run();
    }
}

#[test]
fn process_status_passes_literal_arguments_and_reaps_both_exit_kinds() {
    let source = r#"
        import std::process;
        i32 main() {
            auto separated = ["-c", "test \"$1\" = 'a b' && exit 23; exit 24", "cavo-test", "a b"];
            bool status = match (process::status("/bin/sh", &separated)) {
                Result::Ok(process::ExitStatus::Exited(code)) => code == 23,
                _ => false,
            };
            if (!status) { return 41; }
            auto terminate = ["-c", "kill -TERM $$"];
            bool signaled = match (process::status("/bin/sh", &terminate)) {
                Result::Ok(process::ExitStatus::Signaled(signal)) => signal == 15,
                _ => false,
            };
            if (!signaled) { return 42; }
            auto malformed = ["left\0right"];
            return match (process::status("/bin/sh", &malformed)) {
                Result::Err(process::Error::InteriorNul(index)) if (index == 1) => 0,
                _ => 43,
            };
        }
    "#;
    let image = Image::new();
    if image.build(source, Optimization::O2) {
        image.run();
    }
}
