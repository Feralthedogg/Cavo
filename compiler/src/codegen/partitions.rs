//! Partition Cavo's own IR before LLVM optimization. Each eligible definition
//! has one object owner. Cross-object references get a hidden declaration
//! carrying the same signature and no new validity or aliasing promises.
pub(crate) mod package;
mod stable;
pub(crate) use stable::{canonical_link_identity, concrete_arguments};

use crate::{external::digest::sha256, mono, symbol::Interner};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(crate) struct Unit {
    pub name: String,
    pub ir: String,
}

struct Definition<'a> {
    name: &'a str,
    text: &'a str,
}

struct Module<'a> {
    definitions: Vec<Definition<'a>>,
    declarations: BTreeMap<&'a str, &'a str>,
    annotations: Vec<Annotation<'a>>,
    preamble: String,
}

const NOTE_TYPE: &str = "{ ptr, ptr, ptr, i32, ptr }";

struct Annotation<'a> {
    target: &'a str,
    note: &'a str,
}

struct Graph<'a> {
    indices: BTreeMap<&'a str, usize>,
    references: Vec<BTreeSet<&'a str>>,
}

impl<'a> Graph<'a> {
    fn new(module: &Module<'a>) -> Self {
        Self {
            indices: module
                .definitions
                .iter()
                .enumerate()
                .map(|(index, definition)| (definition.name, index))
                .collect(),
            references: module
                .definitions
                .iter()
                .map(|def| {
                    references(def.text)
                        .filter(|&name| name != def.name)
                        .collect()
                })
                .collect(),
        }
    }
}

struct Edges<'a> {
    imports: BTreeMap<&'a str, BTreeSet<&'a str>>,
    exported: BTreeSet<usize>,
}

fn edges<'a>(
    groups: &[&'a str],
    indices: &BTreeMap<&str, usize>,
    references: &[BTreeSet<&'a str>],
) -> Edges<'a> {
    let mut imports: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
    let mut exported = BTreeSet::new();
    for (group, refs) in groups.iter().copied().zip(references) {
        let imports = imports.entry(group).or_default();
        for &name in refs {
            match indices.get(name) {
                Some(&index) if group != groups[index] => {
                    imports.insert(name);
                    exported.insert(index);
                }
                None => {
                    imports.insert(name);
                }
                _ => {}
            }
        }
    }
    Edges { imports, exported }
}

pub(crate) fn split(
    ir: &str,
    program: &mono::Program,
    symbols: &Interner,
    packages: &BTreeSet<&str>,
    root: &str,
    managed: bool,
) -> Option<Vec<Unit>> {
    if packages.len() < 2 {
        return None;
    }
    let module = Module::parse(ir)?;
    let mut owners = fixed_owners(program, symbols, packages);
    owners.insert("cavo_program_entry".into(), root);
    let fixed: Vec<_> = module
        .definitions
        .iter()
        .map(|def| owners.get(def.name).copied())
        .collect();
    let graph = Graph::new(&module);
    let groups = owners_for(&fixed, &graph.indices, &graph.references, root);
    emit_units(&module, &groups, &graph, program, symbols, managed, None)
}

fn emit_units(
    module: &Module<'_>,
    groups: &[&str],
    graph: &Graph<'_>,
    program: &mono::Program,
    symbols: &Interner,
    managed: bool,
    namespace: Option<&str>,
) -> Option<Vec<Unit>> {
    let distinct: BTreeSet<&str> = groups.iter().copied().collect();
    if distinct.len() <= 1 {
        return None;
    }
    let edges = edges(groups, &graph.indices, &graph.references);
    let mut names = stable::names(module, groups, &graph.indices, program, symbols);
    if let Some(namespace) = namespace {
        scope_exports(module, &edges.exported, &mut names, namespace)?;
    }
    let mut emitted = module.emit(groups, graph, managed, &names, edges)?;
    if emitted.len() > 1 {
        for unit in &mut emitted {
            unit.ir = rename(&unit.ir, &names);
        }
    }
    (emitted.len() > 1).then_some(emitted)
}

fn scope_exports(
    module: &Module<'_>,
    exported: &BTreeSet<usize>,
    names: &mut BTreeMap<String, String>,
    namespace: &str,
) -> Option<()> {
    let mut occupied: BTreeSet<String> = module
        .definitions
        .iter()
        .map(|definition| definition.name)
        .chain(module.declarations.keys().copied())
        .map(str::to_owned)
        .chain(names.values().cloned())
        .collect();
    for &index in exported {
        let definition = &module.definitions[index];
        if !definition.is_local() {
            continue;
        }
        let suffix = names
            .get(definition.name)
            .map_or(definition.name, String::as_str);
        // Libraries can instantiate the same helper or use the same literal.
        // Keep the new hidden symbol local to this package's link namespace.
        let scoped = link_name("pkg", format!("{namespace}\0{suffix}").as_bytes());
        if !occupied.insert(scoped.clone()) {
            return None;
        }
        names.insert(definition.name.to_owned(), scoped);
    }
    Some(())
}

fn link_name(kind: &str, identity: &[u8]) -> String {
    let hash = sha256(identity).to_string();
    format!("__cavo_object_{kind}_{}", &hash[7..39])
}

fn rename(ir: &str, names: &BTreeMap<String, String>) -> String {
    let mut parts = ir.split('@');
    let mut output = String::with_capacity(ir.len());
    output.push_str(parts.next().expect("first text segment"));
    for part in parts {
        output.push('@');
        let end = part.find(|c: char| !symbol_char(c)).unwrap_or(part.len());
        let (name, rest) = part.split_at(end);
        output.push_str(names.get(name).map_or(name, String::as_str));
        output.push_str(rest);
    }
    output
}

fn fixed_owners<'a>(
    program: &mono::Program,
    symbols: &Interner,
    packages: &BTreeSet<&'a str>,
) -> BTreeMap<String, &'a str> {
    let mut owners = BTreeMap::new();
    for instance in &program.instances {
        // Generic instances stay with the unique caller when possible, so
        // inlining within a package includes standard collection adapters.
        if !instance.key.arguments.is_empty() {
            continue;
        }
        let definition = &program.hir.definitions[instance.definition];
        let module = &program.hir.modules[definition.module];
        let Some(namespace) = module
            .path
            .first()
            .and_then(|name| packages.get(symbols.get(*name)))
        else {
            continue;
        };
        owners.insert(format!("__cavo_f_{}", instance.definition.0), *namespace);
    }
    owners
}

fn owners_for<'a>(
    fixed: &[Option<&'a str>],
    indices: &BTreeMap<&str, usize>,
    references: &[BTreeSet<&str>],
    root: &'a str,
) -> Vec<&'a str> {
    let mut owners = fixed.to_vec();
    let mut pending: VecDeque<_> = owners
        .iter()
        .enumerate()
        .filter_map(|(index, owner)| owner.map(|_| index))
        .collect();
    while let Some(index) = pending.pop_front() {
        let owner = owners[index].expect("scheduled object owner");
        for &name in &references[index] {
            let Some(&next) = indices.get(name) else {
                continue;
            };
            if fixed[next].is_some() {
                continue;
            }
            let updated = match owners[next] {
                None => owner,
                Some(existing) if existing == owner => continue,
                Some(_) => "shared",
            };
            if owners[next] != Some(updated) {
                owners[next] = Some(updated);
                pending.push_back(next);
            }
        }
    }
    owners
        .into_iter()
        .map(|owner| owner.unwrap_or(root))
        .collect()
}

struct EmitContext<'a> {
    groups: &'a [&'a str],
    indices: &'a BTreeMap<&'a str, usize>,
    names: &'a BTreeMap<String, String>,
}

impl<'a> Module<'a> {
    fn parse(ir: &'a str) -> Option<Self> {
        let mut module = Self {
            definitions: Vec::new(),
            declarations: BTreeMap::new(),
            annotations: Vec::new(),
            preamble: String::new(),
        };
        let mut rest = ir;
        while !rest.is_empty() {
            let (line, next) = rest.split_once('\n')?;
            if line.starts_with("define ") {
                let (name, _) = symbol(line)?;
                let mut end = line.len() + 1;
                for body in next.split_inclusive('\n') {
                    end += body.len();
                    if body.trim() == "}" {
                        break;
                    }
                }
                let (text, following) = rest.split_at(end);
                if !text.trim_end().ends_with('}') {
                    return None;
                }
                module.definitions.push(Definition { name, text });
                rest = following;
                continue;
            }
            if line.starts_with("declare ") {
                module.declarations.insert(symbol(line)?.0, line);
            } else if line.starts_with('@') {
                let (name, _) = symbol(line)?;
                if name == "llvm.global.annotations" {
                    module.annotations = annotations(line)?;
                } else if name.starts_with("llvm.") {
                    return None;
                } else {
                    module.definitions.push(Definition { name, text: line });
                }
            } else if !line.is_empty() {
                if !(line.starts_with(';')
                    || line.starts_with("target ")
                    || line.starts_with("attributes "))
                {
                    return None;
                }
                module.preamble.push_str(line);
                module.preamble.push('\n');
            }
            rest = next;
        }
        Some(module)
    }

    fn emit(
        &self,
        groups: &[&str],
        graph: &Graph<'_>,
        managed: bool,
        names: &BTreeMap<String, String>,
        edges: Edges<'_>,
    ) -> Option<Vec<Unit>> {
        let mut contents: BTreeMap<&str, (String, usize)> = BTreeMap::new();
        let Edges { imports, exported } = edges;
        let mut order: Vec<usize> = (0..self.definitions.len()).collect();
        order.sort_by(|&a, &b| {
            stable::sort_key(self.definitions[a].name, names)
                .cmp(&stable::sort_key(self.definitions[b].name, names))
        });
        for index in order {
            let definition = &self.definitions[index];
            let group = groups[index];
            let (output, markers) = contents
                .entry(group)
                .or_insert_with(|| (self.preamble.clone(), 0));
            let cross = |name: &str| {
                graph.indices.get(name).is_some_and(|&target| {
                    groups[target] != group && self.definitions[target].is_function()
                })
            };
            if managed && graph.references[index].iter().any(|name| cross(name)) {
                let mut body = String::new();
                definition.write(&mut body, exported.contains(&index))?;
                managed_calls(output, &body, markers, cross)?;
            } else {
                definition.write(output, exported.contains(&index))?;
            }
        }
        let ctx = EmitContext {
            groups,
            indices: &graph.indices,
            names,
        };
        contents
            .into_iter()
            .map(|(name, unit)| self.finish_unit(&ctx, name, unit, imports.get(name)?))
            .collect()
    }

    fn finish_unit(
        &self,
        ctx: &EmitContext<'_>,
        name: &str,
        (mut ir, markers): (String, usize),
        imports: &BTreeSet<&str>,
    ) -> Option<Unit> {
        let mut ordered_imports: Vec<&str> = imports.iter().copied().collect();
        ordered_imports
            .sort_by(|a, b| stable::sort_key(a, ctx.names).cmp(&stable::sort_key(b, ctx.names)));
        for import in ordered_imports {
            if let Some(&index) = ctx.indices.get(import) {
                self.definitions[index].declare(&mut ir)?;
            } else {
                ir.push_str(self.declarations.get(import)?);
                ir.push('\n');
            }
        }
        if markers > 0 && !imports.contains("__llam_managed_target") {
            // `nomerge` prevents -O2 from folding distinct cross-unit target
            // markers into a phi/select before `llam-managed` qualification.
            ir.push_str("declare ptr @__llam_managed_target(ptr) nomerge\n");
        }
        self.notes(&mut ir, ctx, |target| {
            imports.contains(target)
                || ctx
                    .indices
                    .get(target)
                    .is_some_and(|&index| ctx.groups[index] == name)
        })?;
        Some(Unit {
            name: name.into(),
            ir,
        })
    }

    fn notes(
        &self,
        ir: &mut String,
        ctx: &EmitContext<'_>,
        used: impl Fn(&str) -> bool,
    ) -> Option<()> {
        use std::fmt::Write as _;
        let mut entries: Vec<(&str, &str)> = Vec::new();
        for annotation in self.annotations.iter().filter(|entry| used(entry.target)) {
            let original = &self.definitions[*ctx.indices.get(annotation.note)?];
            let (_, value) = original.text.split_once(" = private ")?;
            entries.push((annotation.target, value));
        }
        entries.sort_by(|a, b| {
            (stable::sort_key(a.0, ctx.names), a.1).cmp(&(stable::sort_key(b.0, ctx.names), b.1))
        });
        let mut notes = Vec::with_capacity(entries.len());
        for (target, value) in entries {
            let symbol = format!("@__cavo_partition_note_{}", notes.len());
            let _ = writeln!(ir, "{symbol} = private {value}");
            notes.push(format!(
                "{NOTE_TYPE} {{ ptr @{target}, ptr {symbol}, ptr null, i32 0, ptr null }}"
            ));
        }
        if !notes.is_empty() {
            let _ = writeln!(
                ir,
                "@llvm.global.annotations = appending global [{} x {NOTE_TYPE}] [{}], section \"llvm.metadata\"",
                notes.len(),
                notes.join(", ")
            );
        }
        Some(())
    }
}

fn annotations(line: &str) -> Option<Vec<Annotation<'_>>> {
    let (_, entries) = line.split_once("] [")?;
    let entries = entries.strip_suffix("], section \"llvm.metadata\"")?;
    let entry = "{ ptr, ptr, ptr, i32, ptr } { ptr ";
    let entries = entries.strip_prefix(entry)?;
    entries
        .split(&format!(", {entry}"))
        .map(|entry| {
            let mut names = references(entry);
            let target = names.next()?;
            let note = names.next()?;
            names
                .next()
                .is_none()
                .then_some(Annotation { target, note })
        })
        .collect()
}

impl Definition<'_> {
    fn is_function(&self) -> bool {
        self.text.starts_with("define ")
    }

    fn is_local(&self) -> bool {
        self.text.starts_with("define internal ")
            || (!self.is_function() && self.text.contains(" = private "))
    }

    fn write(&self, output: &mut String, exported: bool) -> Option<()> {
        if !exported {
            output.push_str(self.text);
        } else if let Some(body) = self.text.strip_prefix("define internal ") {
            output.push_str("define hidden ");
            output.push_str(body);
        } else if self.text.starts_with("define ") {
            output.push_str(self.text);
        } else {
            let (name, value) = self.text.split_once(" = private ")?;
            output.push_str(name);
            output.push_str(" = hidden ");
            output.push_str(value);
        }
        output.push('\n');
        Some(())
    }

    fn declare(&self, output: &mut String) -> Option<()> {
        if let Some(body) = self.text.strip_prefix("define ") {
            let (proto, _) = body.split_once(" {")?;
            output.push_str("declare ");
            if let Some(signature) = proto.strip_prefix("internal ") {
                output.push_str("hidden ");
                output.push_str(signature);
            } else {
                output.push_str(proto);
            }
        } else {
            let (name, value) = self.text.split_once(" = private ")?;
            let array = value
                .strip_prefix("unnamed_addr ")
                .unwrap_or(value)
                .strip_prefix("constant [")?;
            let (elements, _) = array.split_once(']')?;
            output.push_str(&format!("{name} = external hidden constant [{elements}]"));
        }
        output.push('\n');
        Some(())
    }
}

fn managed_calls(
    output: &mut String,
    body: &str,
    markers: &mut usize,
    cross: impl Fn(&str) -> bool,
) -> Option<()> {
    use std::fmt::Write as _;
    for line in body.lines() {
        let mut targets = references(line).filter(|name| cross(name));
        let Some(target) = targets.next() else {
            let _ = writeln!(output, "{line}");
            continue;
        };
        let (prefix, arguments) = direct_call(line, target)?;
        if targets.next().is_some() {
            return None;
        }
        let pointer = format!("%cavo_partition_target_{}", *markers);
        *markers += 1;
        let _ = writeln!(
            output,
            "  {pointer} = call ptr @__llam_managed_target(ptr @{target})"
        );
        // `nomerge` on the consuming call prevents -O2 from sinking two
        // cross-unit calls into a shared indirect call over a phi of markers.
        let _ = writeln!(output, "{prefix}{pointer}{arguments} nomerge");
    }
    Some(())
}

// Both the ownership analysis and the marker rewrite use this exact pattern.
// A function address in a vtable, comparison or call argument is not a call edge.
fn direct_call<'a>(line: &'a str, target: &str) -> Option<(&'a str, &'a str)> {
    let (prefix, suffix) = line.split_once('@')?;
    let arguments = suffix.strip_prefix(target)?;
    (prefix.contains(" call ") && arguments.starts_with('(') && arguments.ends_with(')'))
        .then_some((prefix, arguments))
}

fn references(text: &str) -> impl Iterator<Item = &str> {
    text.split('@').skip(1).filter_map(|suffix| {
        let name = &suffix[..suffix
            .find(|c: char| !symbol_char(c))
            .unwrap_or(suffix.len())];
        (!name.is_empty()).then_some(name)
    })
}

fn symbol(line: &str) -> Option<(&str, &str)> {
    let (_, rest) = line.split_once('@')?;
    let end = rest.find(|c: char| !symbol_char(c))?;
    (end != 0).then(|| rest.split_at(end))
}

fn symbol_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '$' | '.' | '-')
}
