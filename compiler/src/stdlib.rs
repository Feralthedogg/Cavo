//! Versioned source distribution embedded in the compiler executable. These are
//! ordinary checked Cavo definitions; loading them grants no blanket trust.

pub(crate) mod body_scope;
pub(crate) mod exports;
pub(crate) mod interface;
pub(crate) mod reachability;

pub(crate) const APP_MODULES: [&str; 5] = ["regex", "url", "tls", "json", "http"];

pub(crate) fn database_sources() -> impl Iterator<Item = (&'static str, &'static str)> {
    IMPORTED
        .iter()
        .filter(|(module, _, _)| *module == "db")
        .map(|&(_, name, source)| (name, source))
}

pub(crate) fn app_sources() -> impl Iterator<Item = (&'static str, &'static str)> {
    IMPORTED
        .iter()
        .filter(|(module, _, _)| APP_MODULES.contains(module))
        .map(|&(_, name, source)| (name, source))
}

pub const SOURCES: &[(&str, &str)] = &[
    ("<std/prelude.cavo>", include_str!("../std/prelude.cavo")),
    ("<std/ptr.cavo>", include_str!("../std/ptr.cavo")),
    ("<std/mem.cavo>", include_str!("../std/mem.cavo")),
    ("<std/slice.cavo>", include_str!("../std/slice.cavo")),
    ("<std/iter.cavo>", include_str!("../std/iter.cavo")),
    ("<std/str.cavo>", include_str!("../std/str.cavo")),
    ("<std/atomic.cavo>", include_str!("../std/atomic.cavo")),
    ("<std/cell.cavo>", include_str!("../std/cell.cavo")),
    ("<std/sync.cavo>", include_str!("../std/sync.cavo")),
    ("<std/sync_rw.cavo>", include_str!("../std/sync_rw.cavo")),
    ("<std/channel.cavo>", include_str!("../std/channel.cavo")),
    ("<std/task.cavo>", include_str!("../std/task.cavo")),
    ("<std/time.cavo>", include_str!("../std/time.cavo")),
    (
        "<std/task_local.cavo>",
        include_str!("../std/task_local.cavo"),
    ),
    ("<std/boxed.cavo>", include_str!("../std/boxed.cavo")),
    ("<std/vec.cavo>", include_str!("../std/vec.cavo")),
    ("<std/string.cavo>", include_str!("../std/string.cavo")),
    ("<std/io.cavo>", include_str!("../std/io.cavo")),
    ("<std/fmt.cavo>", include_str!("../std/fmt.cavo")),
    ("<std/debug.cavo>", include_str!("../std/debug.cavo")),
];

/// Bundled leaf modules, keyed by their `std::` name. No module in SOURCES
/// depends on them, so a compilation parses one only when a loaded module
/// imports it; programs that never name it do not pay for checking it.
pub const IMPORTED: &[(&str, &str, &str)] = &[
    ("math", "<std/math.cavo>", include_str!("../std/math.cavo")),
    ("bit", "<std/bit.cavo>", include_str!("../std/bit.cavo")),
    (
        "bytes",
        "<std/bytes.cavo>",
        include_str!("../std/bytes.cavo"),
    ),
    ("char", "<std/char.cavo>", include_str!("../std/char.cavo")),
    ("path", "<std/path.cavo>", include_str!("../std/path.cavo")),
    ("rand", "<std/rand.cavo>", include_str!("../std/rand.cavo")),
    (
        "signal",
        "<std/signal.cavo>",
        include_str!("../std/signal.cavo"),
    ),
    (
        "sync",
        "<std/sync/coordination.cavo>",
        include_str!("../std/sync/coordination.cavo"),
    ),
    (
        "str",
        "<std/str/search.cavo>",
        include_str!("../std/str/search.cavo"),
    ),
    (
        "io",
        "<std/io/buffering.cavo>",
        include_str!("../std/io/buffering.cavo"),
    ),
    ("cmp", "<std/cmp.cavo>", include_str!("../std/cmp.cavo")),
    ("algo", "<std/algo.cavo>", include_str!("../std/algo.cavo")),
    (
        "alloc",
        "<std/alloc.cavo>",
        include_str!("../std/alloc.cavo"),
    ),
    (
        "alloc",
        "<std/alloc/array_vec.cavo>",
        include_str!("../std/alloc/array_vec.cavo"),
    ),
    (
        "algo",
        "<std/algo/stable.cavo>",
        include_str!("../std/algo/stable.cavo"),
    ),
    ("simd", "<std/simd.cavo>", include_str!("../std/simd.cavo")),
    (
        "arena",
        "<std/arena.cavo>",
        include_str!("../std/arena.cavo"),
    ),
    (
        "collections",
        "<std/collections.cavo>",
        include_str!("../std/collections.cavo"),
    ),
    (
        "collections",
        "<std/collections/deque.cavo>",
        include_str!("../std/collections/deque.cavo"),
    ),
    (
        "collections",
        "<std/collections/heap.cavo>",
        include_str!("../std/collections/heap.cavo"),
    ),
    (
        "collections",
        "<std/collections/bitset.cavo>",
        include_str!("../std/collections/bitset.cavo"),
    ),
    (
        "collections",
        "<std/collections/btree.cavo>",
        include_str!("../std/collections/btree.cavo"),
    ),
    ("db", "<std/db.cavo>", include_str!("../std/db.cavo")),
    (
        "db",
        "<std/db/errors.cavo>",
        include_str!("../std/db/errors.cavo"),
    ),
    (
        "db",
        "<std/db/storage.cavo>",
        include_str!("../std/db/storage.cavo"),
    ),
    (
        "db",
        "<std/db/engine.cavo>",
        include_str!("../std/db/engine.cavo"),
    ),
    (
        "db",
        "<std/db/transaction.cavo>",
        include_str!("../std/db/transaction.cavo"),
    ),
    (
        "db",
        "<std/db/text_scan.cavo>",
        include_str!("../std/db/text_scan.cavo"),
    ),
    (
        "db",
        "<std/db/compaction.cavo>",
        include_str!("../std/db/compaction.cavo"),
    ),
    (
        "db",
        "<std/db/audit.cavo>",
        include_str!("../std/db/audit.cavo"),
    ),
    (
        "db",
        "<std/db/service.cavo>",
        include_str!("../std/db/service.cavo"),
    ),
    (
        "db",
        "<std/db/serializable.cavo>",
        include_str!("../std/db/serializable.cavo"),
    ),
    (
        "db",
        "<std/db/index.cavo>",
        include_str!("../std/db/index.cavo"),
    ),
    (
        "db",
        "<std/db/ordered_scan.cavo>",
        include_str!("../std/db/ordered_scan.cavo"),
    ),
    (
        "db",
        "<std/db/wal.cavo>",
        include_str!("../std/db/wal.cavo"),
    ),
    (
        "db",
        "<std/db/persistence.cavo>",
        include_str!("../std/db/persistence.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/protocol.cavo>",
        include_str!("../std/db/tcp/protocol.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/limits.cavo>",
        include_str!("../std/db/tcp/limits.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/chunks.cavo>",
        include_str!("../std/db/tcp/chunks.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/point.cavo>",
        include_str!("../std/db/tcp/point.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/scan.cavo>",
        include_str!("../std/db/tcp/scan.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/scan_stream.cavo>",
        include_str!("../std/db/tcp/scan_stream.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/server.cavo>",
        include_str!("../std/db/tcp/server.cavo"),
    ),
    (
        "db",
        "<std/db/tcp/client.cavo>",
        include_str!("../std/db/tcp/client.cavo"),
    ),
    ("env", "<std/env.cavo>", include_str!("../std/env.cavo")),
    ("ffi", "<std/ffi.cavo>", include_str!("../std/ffi.cavo")),
    ("fs", "<std/fs.cavo>", include_str!("../std/fs.cavo")),
    (
        "fs",
        "<std/fs/helpers.cavo>",
        include_str!("../std/fs/helpers.cavo"),
    ),
    ("net", "<std/net.cavo>", include_str!("../std/net.cavo")),
    (
        "net",
        "<std/net/address.cavo>",
        include_str!("../std/net/address.cavo"),
    ),
    (
        "net",
        "<std/net/unix.cavo>",
        include_str!("../std/net/unix.cavo"),
    ),
    (
        "tls_backend",
        "<std/tls_backend.cavo>",
        include_str!("../std/tls_backend.cavo"),
    ),
    ("num", "<std/num.cavo>", include_str!("../std/num.cavo")),
    (
        "parallel",
        "<std/parallel.cavo>",
        include_str!("../std/parallel.cavo"),
    ),
    (
        "process",
        "<std/process.cavo>",
        include_str!("../std/process.cavo"),
    ),
    (
        "process",
        "<std/process/command.cavo>",
        include_str!("../std/process/command.cavo"),
    ),
    (
        "regex",
        "<std/regex.cavo>",
        include_str!("../std/regex.cavo"),
    ),
    (
        "regex",
        "<std/regex/compile.cavo>",
        include_str!("../std/regex/compile.cavo"),
    ),
    (
        "regex",
        "<std/regex/classes.cavo>",
        include_str!("../std/regex/classes.cavo"),
    ),
    ("url", "<std/url.cavo>", include_str!("../std/url.cavo")),
    (
        "url",
        "<std/url/percent.cavo>",
        include_str!("../std/url/percent.cavo"),
    ),
    (
        "url",
        "<std/url/reference.cavo>",
        include_str!("../std/url/reference.cavo"),
    ),
    ("tls", "<std/tls.cavo>", include_str!("../std/tls.cavo")),
    (
        "tls",
        "<std/tls/stream.cavo>",
        include_str!("../std/tls/stream.cavo"),
    ),
    ("json", "<std/json.cavo>", include_str!("../std/json.cavo")),
    (
        "json",
        "<std/json/parse.cavo>",
        include_str!("../std/json/parse.cavo"),
    ),
    (
        "json",
        "<std/json/text.cavo>",
        include_str!("../std/json/text.cavo"),
    ),
    (
        "json",
        "<std/json/encode.cavo>",
        include_str!("../std/json/encode.cavo"),
    ),
    (
        "json",
        "<std/json/index.cavo>",
        include_str!("../std/json/index.cavo"),
    ),
    (
        "json",
        "<std/json/builder.cavo>",
        include_str!("../std/json/builder.cavo"),
    ),
    (
        "json",
        "<std/json/lines.cavo>",
        include_str!("../std/json/lines.cavo"),
    ),
    ("http", "<std/http.cavo>", include_str!("../std/http.cavo")),
    (
        "http",
        "<std/http/head.cavo>",
        include_str!("../std/http/head.cavo"),
    ),
    (
        "http",
        "<std/http/body.cavo>",
        include_str!("../std/http/body.cavo"),
    ),
    (
        "http",
        "<std/http/write.cavo>",
        include_str!("../std/http/write.cavo"),
    ),
    (
        "http",
        "<std/http/transport.cavo>",
        include_str!("../std/http/transport.cavo"),
    ),
    (
        "http",
        "<std/http/server.cavo>",
        include_str!("../std/http/server.cavo"),
    ),
    (
        "http",
        "<std/http/router.cavo>",
        include_str!("../std/http/router.cavo"),
    ),
    (
        "http",
        "<std/http/client.cavo>",
        include_str!("../std/http/client.cavo"),
    ),
];

pub fn identity() -> crate::external::Digest {
    let mut descriptor = String::from("cavo.std.source.1\0");
    let imported = IMPORTED.iter().map(|&(_, name, text)| (name, text));
    for (name, text) in SOURCES.iter().copied().chain(imported) {
        descriptor.push_str(name);
        descriptor.push('\0');
        descriptor.push_str(&crate::external::digest::sha256(text.as_bytes()).to_string());
        descriptor.push('\0');
    }
    crate::external::digest::sha256(descriptor.as_bytes())
}
