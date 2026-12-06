//! Versioned source distribution embedded in the compiler executable. These are
//! ordinary checked Cavo definitions; loading them grants no blanket trust.

pub(crate) mod body_scope;
pub(crate) mod exports;
pub(crate) mod interface;
pub(crate) mod reachability;
mod sources;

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

// Share one named allocation across codegen units while keeping const access.
pub const SOURCES: &[(&str, &str)] = &CORE_SOURCES;

/// Bundled leaf modules, keyed by their `std::` name. No module in SOURCES
/// depends on them, so a compilation parses one only when a loaded module
/// imports it; programs that never name it do not pay for checking it.
pub const IMPORTED: &[(&str, &str, &str)] = &IMPORTED_SOURCES;

macro_rules! embed_sources {
    (core [$($core:literal,)*], imported [$(($module:literal, $path:literal),)*],) => {
        static CORE_SOURCES: [(&str, &str); [$($core,)*].len()] = [
            $((concat!("<std/", $core, ">"), include_str!(concat!("../std/", $core))),)*
        ];
        static IMPORTED_SOURCES: [(&str, &str, &str); [$($path,)*].len()] = [
            $(($module, concat!("<std/", $path, ">"), include_str!(concat!("../std/", $path))),)*
        ];
    };
}

sources::bundled_files!(embed_sources);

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
