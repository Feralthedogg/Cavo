pub(super) use crate::build_cache::{identity, read, timing, trace, workers};

pub(super) mod cleanup;
mod codec;
pub(super) mod frontend;
mod generics;
pub(super) mod native;
mod receipt;
pub(super) use receipt::{read_build_warnings, save_build_warnings};

pub(crate) fn enabled() -> bool {
    std::env::var_os("CAVO_NO_INCREMENTAL").is_none()
}

/// Include the resolved alias edges as well as content, since a manifest's
/// relative dependency may resolve to a different physical package.
pub(crate) fn graph_fields(graph: &crate::packages::Graph) -> Vec<&[u8]> {
    let mut fields = vec![graph.packages[graph.root].namespace.as_bytes()];
    for package in &graph.packages {
        fields.extend([package.namespace.as_bytes(), package.digest.as_bytes()]);
        for (alias, &index) in &package.dependencies {
            fields.extend([alias.as_bytes(), graph.packages[index].namespace.as_bytes()]);
        }
    }
    fields
}
