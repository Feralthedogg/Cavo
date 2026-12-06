use crate::{
    completion_kind,
    source::FileId,
    stdlib_sources,
    symbol::Interner,
    syntax::{
        ast::{Ast, Visibility},
        lexer, parser,
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{self, BufWriter, Write},
    path::Path,
};

macro_rules! source_paths {
    (core [$($core:literal,)*], imported [$(($module:literal, $path:literal),)*],) => {
        const SOURCES: &[&str] = &[$(concat!("std/", $core),)* $(concat!("std/", $path),)*];
    };
}

stdlib_sources::bundled_files!(source_paths);

type Exports = BTreeMap<String, BTreeSet<(String, u8)>>;

pub(super) fn write(path: &Path) -> io::Result<()> {
    let mut exports = Exports::new();
    for source in SOURCES {
        collect_exports(&fs::read_to_string(source)?, &mut exports);
    }
    let mut output = BufWriter::new(File::create(path)?);
    for (namespace, items) in exports {
        write!(output, "{namespace}")?;
        for (name, kind) in items {
            write!(output, "\t{name}:{kind}")?;
        }
        writeln!(output)?;
    }
    output.flush()
}

fn collect_exports(source: &str, exports: &mut Exports) {
    let file = FileId(0);
    let mut symbols = Interner::default();
    let mut diagnostics = Vec::new();
    let mut ast = Ast::default();
    let tokens = lexer::lex_text(file, source, &mut symbols, &mut diagnostics);
    parser::parse(file, &tokens, &mut symbols, &mut ast, &mut diagnostics);

    // Keep the same recovered declarations a live parse would expose.
    let [module] = ast.modules.as_slice() else {
        return;
    };
    let [root, leaf] = module.name.as_slice() else {
        return;
    };
    if symbols.get(root.symbol) != "std" {
        return;
    }
    let namespace = format!("std::{}", symbols.get(leaf.symbol));
    let names = module
        .items
        .iter()
        .map(|&id| ast.item(id))
        .filter_map(|item| {
            let name = item
                .name
                .filter(|_| item.visibility == Visibility::Public)?;
            Some((
                symbols.get(name.symbol).into(),
                completion_kind::of_item(&item.kind),
            ))
        });
    exports.entry(namespace).or_default().extend(names);
}
