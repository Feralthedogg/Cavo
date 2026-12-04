//! Reuse native bodies across edits to application-standard generic bodies.
//! Everything outside the selected bodies, including impls and layouts, stays
//! in the shared key. Each unit records the templates its proofs or code used.

use crate::{
    Compilation,
    build_cache::compiler_identity,
    external::Digest,
    hir, mono,
    source::{FileId, Span},
    stdlib::{self, APP_MODULES, interface::Interface},
    syntax::{
        ast::{GenericParam, Item, ItemKind, Visibility},
        token::TokenKind,
    },
};
use std::collections::{BTreeSet, HashSet};

type BodyIndex = u16;
pub(super) type Dependency = (BodyIndex, Digest);

struct Template {
    file: &'static str,
    declaration: u32,
    body: Span,
    digest: Digest,
}

pub(super) struct StandardDependencies {
    pub key: Digest,
    templates: Vec<Template>,
}

impl StandardDependencies {
    pub fn read(interface: &Interface) -> Option<Self> {
        let mut syntax = Compilation::default();
        let files = stdlib::app_sources().collect::<Vec<_>>();
        for &(file, text) in &files {
            let id = syntax.sources.add(file, text.to_owned()).ok()?;
            syntax.parse(id);
        }
        if !syntax.diagnostics.is_empty() {
            return None;
        }
        let templates = collect(&syntax, &files)?;
        let declarations = interface
            .declaration_identity(|file, offset| projected_offset(&templates, file, offset))?;
        let source = source_shape(&syntax, &files, &templates);
        let key = compiler_identity(
            "cavo.native.app-body-interface.v1",
            &[&declarations.0, &source.0],
        );
        Some(Self { key, templates })
    }

    pub fn matches(&self, (index, digest): Dependency) -> bool {
        self.templates
            .get(usize::from(index))
            .is_some_and(|template| template.digest == digest)
    }

    pub fn used_by(
        &self,
        compilation: &Compilation,
        hir: &hir::Program,
        root: hir::DefId,
        concrete: &mono::Program,
    ) -> Vec<Dependency> {
        // The template check considers indirect dispatch and implicit drop.
        // The concrete graph also records the choices made after substitution.
        let roots = HashSet::from([hir.definitions[root].span]);
        let live = stdlib::reachability::function_templates(hir, &roots, &HashSet::new());
        let mut used = collect_uses(&self.templates, compilation, hir, &live);
        for instance in &concrete.instances {
            let span = concrete.hir.definitions[instance.key.definition].span;
            if let Some(index) = find(&self.templates, compilation, span) {
                used.insert(index);
            }
        }
        used.into_iter()
            .map(|index| (index, self.templates[usize::from(index)].digest))
            .collect()
    }
}

fn collect_uses(
    templates: &[Template],
    compilation: &Compilation,
    hir: &hir::Program,
    live: &[bool],
) -> BTreeSet<BodyIndex> {
    hir.definitions
        .iter()
        .zip(live)
        .filter(|(_, reachable)| **reachable)
        .filter_map(|(definition, _)| find(templates, compilation, definition.span))
        .collect()
}

fn find(templates: &[Template], compilation: &Compilation, span: Span) -> Option<BodyIndex> {
    let name = compilation.sources.file(span.file).path.to_str()?;
    templates
        .iter()
        .position(|template| template.file == name && template.declaration == span.start)
        .and_then(|index| BodyIndex::try_from(index).ok())
}

fn collect(syntax: &Compilation, files: &[(&'static str, &str)]) -> Option<Vec<Template>> {
    let mut templates = Vec::new();
    for module in &syntax.ast.modules {
        let source = syntax.sources.file(module.file);
        for &id in &module.items {
            let item = syntax.ast.item(id);
            if let Some((declaration, body)) = eligible(syntax, item) {
                let (line, column) = source.location(body.start);
                let digest = compiler_identity(
                    "cavo.native.standard-template.v1",
                    &[
                        source.slice(body).as_bytes(),
                        &line.to_le_bytes(),
                        &column.to_le_bytes(),
                    ],
                );
                let file = files.get(module.file.0 as usize)?.0;
                templates.push(Template {
                    file,
                    declaration,
                    body,
                    digest,
                });
            }
        }
    }
    BodyIndex::try_from(templates.len()).ok()?;
    templates.sort_unstable_by_key(|template| (template.body.file, template.body.start));
    Some(templates)
}

fn eligible(syntax: &Compilation, item: &Item) -> Option<(u32, Span)> {
    let ItemKind::Function(function) = &item.kind else {
        return None;
    };
    // Only ordinary free templates with an explicit unrestricted effect row.
    // The projection never masks declarations, CTFE bodies or impl methods.
    let [attribute] = item.attributes.as_slice() else {
        return None;
    };
    if item.visibility != Visibility::Public
        || function.constant
        || function.generics.is_empty()
        || !function
            .generics
            .iter()
            .all(|parameter| matches!(parameter, GenericParam::Type { .. }))
        || !function.clauses.is_empty()
        || syntax.symbols.get(attribute.name.symbol) != "effects"
        || !matches!(attribute.arguments.as_slice(), [token] if token.kind == TokenKind::Star)
    {
        return None;
    }
    Some((item.name?.span.start, function.body.as_ref()?.span))
}

fn projected_offset(templates: &[Template], file: &str, offset: u32) -> Option<u32> {
    let mut projected = offset;
    for template in templates.iter().filter(|template| template.file == file) {
        let body = template.body;
        if offset < body.start {
            break;
        }
        if offset < body.end {
            return None;
        }
        projected = projected.checked_sub(body.end - body.start - 1)?;
    }
    Some(projected)
}

fn source_shape(syntax: &Compilation, files: &[(&str, &str)], templates: &[Template]) -> Digest {
    // A template's text and starting coordinates already identify its diagnostic sites.
    let locations = super::super::root::diagnostic_locations(syntax, |span| {
        !templates.iter().any(|template| {
            let body = template.body;
            body.file == span.file && body.start <= span.start && span.end <= body.end
        })
    });
    let mut fields = Vec::new();
    for (file, text) in stdlib::SOURCES.iter().copied().chain(
        stdlib::IMPORTED
            .iter()
            .filter(|(module, _, _)| !APP_MODULES.contains(module))
            .map(|&(_, file, text)| (file, text)),
    ) {
        fields.extend([file.as_bytes(), text.as_bytes()]);
    }
    for (index, &(name, source)) in files.iter().enumerate() {
        let file = FileId(index as u32);
        fields.push(name.as_bytes());
        let mut start = 0;
        for template in templates
            .iter()
            .filter(|template| template.body.file == file)
        {
            let body = template.body;
            fields.extend([&source.as_bytes()[start..body.start as usize], b"{"]);
            start = body.end as usize;
        }
        fields.extend([
            &source.as_bytes()[start..],
            locations.get(&file).map_or(&[], Vec::as_slice),
        ]);
    }
    compiler_identity("cavo.native.standard-declarations.v1", &fields)
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "<std/http/template-probe.cavo>";
    const SOURCE: &str = r#"
        module sample;
        struct Config { i32 count; }
        impl Config {
            @effects(*) i32 count(&self) { return self.count; }
        }
        @effects(*) pub i32 serve<T: Copy>(T value) { return 7; }
        i32 dependency() { return serve::<i32>(0); }
        i32 unrelated() { return 41; }
    "#;

    fn parse(text: &str) -> Compilation {
        let mut syntax = Compilation::default();
        let id = syntax.sources.add(FILE, text.to_owned()).unwrap();
        syntax.parse(id);
        assert!(syntax.diagnostics.is_empty(), "{:?}", syntax.diagnostics);
        syntax
    }

    fn project(text: &str) -> (Digest, Vec<Template>) {
        let files = [(FILE, text)];
        let syntax = parse(text);
        let templates = collect(&syntax, &files).unwrap();
        (source_shape(&syntax, &files, &templates), templates)
    }

    #[test]
    fn standard_dependencies_project_bodies_and_keep_layout_and_methods() {
        let edited = SOURCE.replace("return 7;", "i32 changed = 30;\n return changed;");
        let (old_shape, old_templates) = project(SOURCE);
        let (new_shape, new_templates) = project(&edited);
        assert_eq!(old_templates.len(), 1);
        assert_eq!(old_shape, new_shape);
        assert_ne!(old_templates[0].digest, new_templates[0].digest);
        let start = |source: &str| source.find("dependency()").unwrap() as u32;
        assert_eq!(
            projected_offset(&old_templates, FILE, start(SOURCE)),
            projected_offset(&new_templates, FILE, start(&edited)),
        );
        let layout = SOURCE.replace("i32 count;", "u64 padding; i32 count;");
        assert_ne!(old_shape, project(&layout).0);
        let method = SOURCE.replace("return self.count;", "return self.count + 1;");
        assert_ne!(old_shape, project(&method).0);
    }

    #[test]
    fn standard_dependencies_keep_template_diagnostics_in_the_body_key() {
        let (original_shape, original_templates) = project(SOURCE);
        for call in [r#"assert(true, "inside");"#, r#"panic("inside");"#] {
            let source = SOURCE.replace("return 7;", &format!("{call} return 7;"));
            let moved = source.replace(call, &format!("\n            {call}"));
            let (shape, templates) = project(&source);
            let (moved_shape, moved_templates) = project(&moved);
            assert_eq!(original_shape, shape, "{call}");
            assert_eq!(shape, moved_shape, "{call}");
            assert_ne!(original_templates[0].digest, templates[0].digest, "{call}");
            assert_ne!(templates[0].digest, moved_templates[0].digest, "{call}");
        }
    }

    #[test]
    fn standard_dependencies_keep_shifted_shared_diagnostics_in_the_shared_key() {
        for call in [r#"assert(true, "outside");"#, r#"panic("outside");"#] {
            let source = SOURCE.replace("return 41;", &format!("{call} return 41;"));
            let moved = source.replace("return 7;", "\n return 7;");
            assert_ne!(project(&source).0, project(&moved).0, "{call}");
        }
    }

    #[test]
    fn standard_dependencies_follow_typed_function_references() {
        let (_, templates) = project(SOURCE);
        let mut checked = Compilation::with_std();
        let file = checked.sources.add(FILE, SOURCE.into()).unwrap();
        checked.parse(file);
        let hir = checked
            .check_types()
            .unwrap_or_else(|| panic!("{:?}", checked.diagnostics));
        for (name, expected) in [
            ("dependency", BTreeSet::from([0])),
            ("unrelated", BTreeSet::new()),
        ] {
            let definition = hir
                .definitions
                .iter()
                .find(|definition| {
                    definition.span.file == file && checked.symbols.get(definition.name) == name
                })
                .unwrap();
            let roots = HashSet::from([definition.span]);
            let live = stdlib::reachability::function_templates(&hir, &roots, &HashSet::new());
            assert_eq!(collect_uses(&templates, &checked, &hir, &live), expected);
        }
    }
}
