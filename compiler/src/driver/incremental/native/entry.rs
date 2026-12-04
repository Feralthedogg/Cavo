//! Concrete calls that the executable image can supply to later entry bodies.
use super::{PackageInput, UnitBindings, identity};
use crate::{
    Compilation, external::Digest, hir, mir, mono, source::Span, symbol::Interner,
    syntax::ast::ItemKind,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

const MAX_EXPORTS: usize = 256;
type Callee = (Digest, Digest);

#[derive(Default)]
pub(super) struct Catalog(BTreeMap<Callee, mono::ImageInstance>);

pub(super) struct Export {
    key: Callee,
    pub kind: mono::ImageInstance,
}

impl Export {
    pub fn symbol(&self) -> String {
        link_name(self.key)
    }
}

impl Catalog {
    pub fn encode(&self, data: &mut Vec<u8>) {
        data.extend_from_slice(&(self.0.len() as u16).to_le_bytes());
        for ((definition, arguments), kind) in &self.0 {
            data.extend_from_slice(&definition.0);
            data.extend_from_slice(&arguments.0);
            data.push(u8::from(matches!(kind, mono::ImageInstance::Destructor)));
        }
    }

    pub fn decode(data: &[u8]) -> Option<(Self, &[u8])> {
        let (count, data) = data.split_at_checked(2)?;
        let n = u16::from_le_bytes(count.try_into().ok()?) as usize;
        if n > MAX_EXPORTS {
            return None;
        }
        let (entries, tail) = data.split_at_checked(n * 65)?;
        let mut catalog = Self::default();
        for pair in entries.as_chunks::<65>().0 {
            let key = (
                Digest(pair[..32].try_into().ok()?),
                Digest(pair[32..64].try_into().ok()?),
            );
            let kind = match pair[64] {
                0 => mono::ImageInstance::Function,
                1 => mono::ImageInstance::Destructor,
                _ => return None,
            };
            if catalog.0.insert(key, kind).is_some() {
                return None;
            }
        }
        Some((catalog, tail))
    }

    pub fn spans(&self, c: &Compilation) -> HashMap<Span, Digest> {
        if self.0.is_empty() {
            return HashMap::new();
        }
        let needed: BTreeSet<_> = self.0.keys().map(|p| p.0).collect();
        declarations(c)
            .into_iter()
            .filter(|(_, key)| needed.contains(key))
            .collect()
    }

    pub fn resolve(
        &self,
        definition: Digest,
        hir: &hir::Program,
        key: &mono::InstanceKey,
        symbols: &Interner,
    ) -> Option<Export> {
        let key = instance_key(definition, hir, key, symbols)?;
        let &kind = self.0.get(&key)?;
        Some(Export { key, kind })
    }
}

// Use declared names in source order. Editing a body can move later byte
// offsets. The package action already covers every declaration and import.
fn declarations(c: &Compilation) -> HashMap<Span, Digest> {
    let mut by_file = BTreeMap::new();
    for item in &c.ast.items {
        if let Some(name) = item.name
            && matches!(item.kind, ItemKind::Function(_))
        {
            by_file
                .entry(name.span.file)
                .or_insert_with(Vec::new)
                .push(name);
        }
    }
    let mut result = HashMap::new();
    for (file, mut names) in by_file {
        names.sort_unstable_by_key(|n| n.span.start);
        let path = c.sources.file(file).path.as_os_str().as_encoded_bytes();
        let mut counts = HashMap::<_, u32>::new();
        for name in names {
            let ordinal = counts.entry(name.symbol).or_default();
            let key = identity(
                "cavo.native.entry-declaration.v1",
                &[
                    path,
                    c.symbols.get(name.symbol).as_bytes(),
                    &ordinal.to_le_bytes(),
                ],
            );
            result.insert(name.span, key);
            *ordinal += 1;
        }
    }
    result
}

fn instance_key(
    def: Digest,
    hir: &hir::Program,
    key: &mono::InstanceKey,
    symbols: &Interner,
) -> Option<Callee> {
    let arguments = crate::codegen::partitions::concrete_arguments(hir, symbols, &key.arguments)?;
    Some((
        def,
        identity("cavo.native.entry-arguments.v1", &[arguments.as_bytes()]),
    ))
}

fn link_name((def, args): Callee) -> String {
    super::symbols::symbol(&format!("entry-callee/{def}/{args}"))
}

pub(super) fn exports(
    c: &Compilation,
    program: &mut mono::Program,
    entry: hir::DefId,
    input: PackageInput<'_>,
    bindings: &mut UnitBindings,
) -> Catalog {
    let declarations = declarations(c);
    let summaries: BTreeSet<_> = program
        .analysis
        .borrows
        .summaries
        .iter()
        .filter(|s| {
            s.complete
                && !s.limited
                && s.assumptions.is_empty()
                && program
                    .analysis
                    .borrows
                    .declared_complete
                    .contains(&s.definition)
        })
        .map(|s| s.definition)
        .collect();
    let Ok(frames) = crate::tasks::independent_frames(
        &program.mir,
        &mut program.hir,
        &c.symbols,
        &program.analysis.effects.functions,
        &program.analysis.contracts,
    ) else {
        return Catalog::default();
    };
    if !frames.assumptions.is_empty() {
        return Catalog::default();
    }
    let destructors: BTreeSet<_> = program
        .drop_instances
        .iter()
        .map(|drop| program.instances[drop.instance.0 as usize].definition)
        .filter(|id| !bindings.exports.contains_key(id) && !bindings.imports.contains_key(id))
        .collect();
    let candidates = callees(program, entry, &destructors, bindings);
    let known_drops = program
        .analysis
        .borrows
        .checked_image_destructors(&mut program.hir, &destructors);
    let mut catalog = Catalog::default();
    for instance in &program.instances {
        let id = instance.definition;
        if !candidates.contains(&id)
            || !summaries.contains(&id)
            || !frames.established.contains(&id)
            || !program
                .hir
                .modular
                .functions
                .contains_key(&instance.key.definition)
        {
            continue;
        }
        let span = program.hir.definitions[instance.key.definition].span;
        if input.plan.is_some_and(|p| {
            c.sources
                .file(span.file)
                .path
                .to_str()
                .is_some_and(|file| p.bodies.at(file, span.start).is_some())
        }) {
            continue;
        }
        let kind = if known_drops.contains(&id) {
            mono::ImageInstance::Destructor
        } else if destructors.contains(&id) {
            continue;
        } else {
            mono::ImageInstance::Function
        };
        if let Some(&def) = declarations.get(&span)
            && let Some(pair) = instance_key(def, &program.hir, &instance.key, &c.symbols)
        {
            if catalog.0.len() == MAX_EXPORTS {
                break;
            }
            if let std::collections::btree_map::Entry::Vacant(slot) = catalog.0.entry(pair) {
                slot.insert(kind);
                bindings.exports.insert(id, link_name(pair));
            }
        }
    }
    catalog
}

fn callees(
    program: &mono::Program,
    entry: hir::DefId,
    destructors: &BTreeSet<hir::DefId>,
    bindings: &UnitBindings,
) -> HashSet<hir::DefId> {
    let bodies: HashMap<_, _> = program
        .mir
        .functions
        .iter()
        .map(|b| (b.definition, b))
        .collect();
    let mut live = HashSet::new();
    // The implicit destructor calls are in elaborated cleanup, not in Call
    // terminators. These concrete destructors already belong to this image.
    let mut pending = vec![entry];
    pending.extend(destructors);
    while let Some(id) = pending.pop() {
        if !live.insert(id) {
            continue;
        }
        if let Some(body) = bodies.get(&id) {
            for block in &body.blocks {
                if let mir::Terminator::Call {
                    callee: mir::Operand::Function { definition, .. },
                    ..
                } = &block.terminator
                    && !bindings.exports.contains_key(definition)
                    && !bindings.imports.contains_key(definition)
                {
                    pending.push(*definition);
                }
            }
        }
    }
    live.remove(&entry);
    live
}
