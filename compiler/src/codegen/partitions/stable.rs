//! Build collision-free, DefId-independent symbol names for partitioned IR units.
use super::{Module, link_name, rename};
use crate::{
    external::interface::qualified,
    hir,
    mir::drop::{ArrayLength, Glue, GlueKind},
    mono,
    symbol::Interner,
    types::{
        CallableEffects, ConstId, ConstKind, ConstValue, EffectRowId, EffectTerm, GenericArg,
        Region, Ty, TyId,
    },
};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fmt::Write as _,
};

const MAX_TYPE_DEPTH: usize = 64;

pub(super) fn names(
    module: &Module<'_>,
    groups: &[&str],
    indices: &BTreeMap<&str, usize>,
    program: &mono::Program,
    symbols: &Interner,
) -> BTreeMap<String, String> {
    let existing = existing_symbols(module);
    let synthetic = synthetic_identities(&program.hir, symbols);
    let encoder = TypeEncoder::new(&program.hir, symbols, &synthetic);
    let mut candidates = Vec::new();
    collect_function_candidates(program, &encoder, &existing, &mut candidates);
    collect_drop_candidates(program, &encoder, &existing, &mut candidates);
    collect_string_candidates(module, &mut candidates);
    let mut map = resolve_renames(candidates, groups, indices, &existing);
    collect_vtable_renames(module, &existing, &mut map);
    map
}

pub(crate) fn canonical_link_identity(
    hir: &hir::Program,
    symbols: &Interner,
    definition: hir::DefId,
) -> Option<String> {
    let synthetic = HashMap::new();
    let encoder = TypeEncoder::new(hir, symbols, &synthetic);
    let namer = FunctionNamer::new(hir, &encoder);
    let mut out = String::new();
    namer.write_definition_identity(definition, &mut out)?;
    Some(out)
}

/// Encode only concrete, source-named payloads for checked cross-unit calls.
/// Synthetic environments, type parameters, and function values stay local.
pub(crate) fn concrete_arguments(
    hir: &hir::Program,
    symbols: &Interner,
    args: &[GenericArg],
) -> Option<String> {
    fn stable(hir: &hir::Program, arg: GenericArg, depth: usize) -> bool {
        if depth > MAX_TYPE_DEPTH {
            return false;
        }
        let ty = match arg {
            GenericArg::Type(ty) => ty,
            GenericArg::Const(id) => {
                return matches!(hir.types.const_term(id).kind, ConstKind::Value(_));
            }
            GenericArg::Effect(id) => return hir.types.resolved_effect_row(id).terms.is_empty(),
            GenericArg::Lifetime(region) => return region == Region::Static,
        };
        match hir.types.get(ty) {
            Ty::Void | Ty::Bool | Ty::Char | Ty::Str | Ty::Integer { .. } | Ty::Float { .. } => {
                true
            }
            Ty::Reference {
                region: Region::Static,
                inner,
                ..
            }
            | Ty::Pointer { inner, .. }
            | Ty::Slice(inner)
            | Ty::Array { inner, .. } => stable(hir, GenericArg::Type(*inner), depth + 1),
            Ty::Named {
                definition,
                arguments,
            } => {
                !hir.closures.iter().any(|c| c.environment == *definition)
                    && !hir.tasks.captures.contains(definition)
                    && arguments.iter().all(|&a| stable(hir, a, depth + 1))
            }
            _ => false,
        }
    }
    // Mono normalizes lifetime-only definitions to their universal signature.
    let universal = args
        .iter()
        .all(|arg| matches!(arg, GenericArg::Lifetime(_)));
    if !universal && !args.iter().all(|&arg| stable(hir, arg, 0)) {
        return None;
    }
    let names = HashMap::new();
    let mut result = String::new();
    TypeEncoder::new(hir, symbols, &names)
        .state(None, &mut result)
        .write_args(args, 0)?;
    Some(result)
}

pub(super) fn source_instances(
    program: &mono::Program,
    symbols: &Interner,
    select: impl Fn(hir::DefId, &str) -> bool,
) -> std::vec::IntoIter<(hir::DefId, String)> {
    let hir = &program.hir;
    let synthetic = synthetic_identities(hir, symbols);
    let encoder = TypeEncoder::new(hir, symbols, &synthetic);
    let namer = FunctionNamer::new(hir, &encoder);
    program
        .instances
        .iter()
        .filter_map(|instance| {
            let def = &hir.definitions[instance.key.definition];
            let namespace = hir.modules[def.module].path.first()?;
            if synthetic.contains_key(&instance.key.definition)
                || !select(instance.definition, symbols.get(*namespace))
            {
                return None;
            }
            Some((instance.definition, namer.instance_identity(instance)?))
        })
        .collect::<Vec<_>>()
        .into_iter()
}

pub(super) fn sort_key<'a>(
    name: &'a str,
    names: &'a BTreeMap<String, String>,
) -> (&'a str, &'a str) {
    (names.get(name).map_or(name, String::as_str), name)
}

fn existing_symbols<'a>(module: &Module<'a>) -> HashSet<&'a str> {
    module
        .definitions
        .iter()
        .map(|def| def.name)
        .chain(module.declarations.keys().copied())
        .collect()
}

/// Assign per-enclosing-symbol local ordinals to closures and task captures so
/// edits in unrelated packages do not shift their names.
fn synthetic_identities(hir: &hir::Program, symbols: &Interner) -> HashMap<hir::DefId, String> {
    let mut names = HashMap::new();
    index_closures(hir, symbols, &mut names);
    index_captures(hir, symbols, &mut names);
    names
}

fn index_closures(hir: &hir::Program, symbols: &Interner, names: &mut HashMap<hir::DefId, String>) {
    let mut closures: Vec<_> = hir.closures.iter().collect();
    closures.sort_by_key(|closure| {
        let def = &hir.definitions[closure.environment];
        (
            qualified(hir, symbols, closure.environment),
            def.span.start,
            def.span.end,
        )
    });
    let mut counts: HashMap<String, usize> = HashMap::new();
    for closure in closures {
        let base = qualified(hir, symbols, closure.environment);
        let ordinal = *counts
            .entry(base.clone())
            .and_modify(|n| *n += 1)
            .or_insert(0);
        names.insert(
            closure.environment,
            format!("closure_env({base}#{ordinal})"),
        );
        names.insert(closure.function, format!("closure_fn({base}#{ordinal})"));
        for &(kind, adapter) in &closure.adapters {
            names.insert(
                adapter,
                format!("closure_adapter({base}#{ordinal}:{kind:?})"),
            );
        }
    }
}

fn index_captures(hir: &hir::Program, symbols: &Interner, names: &mut HashMap<hir::DefId, String>) {
    let mut captures = hir.tasks.captures.to_vec();
    captures.sort_by_key(|&def_id| {
        let def = &hir.definitions[def_id];
        (
            qualified(hir, symbols, def_id),
            def.span.start,
            def.span.end,
        )
    });
    let mut counts: HashMap<String, usize> = HashMap::new();
    for def_id in captures {
        let base = qualified(hir, symbols, def_id);
        let ordinal = *counts
            .entry(base.clone())
            .and_modify(|n| *n += 1)
            .or_insert(0);
        names.insert(def_id, format!("task_capture({base}#{ordinal})"));
    }
}

struct Candidate {
    old: String,
    kind: &'static str,
    identity: String,
    proposed: String,
}

impl Candidate {
    fn new(old: String, kind: &'static str, identity: String) -> Self {
        let proposed = link_name(kind, identity.as_bytes());
        Self {
            old,
            kind,
            identity,
            proposed,
        }
    }
}

fn collect_function_candidates(
    program: &mono::Program,
    encoder: &TypeEncoder<'_>,
    existing: &HashSet<&str>,
    candidates: &mut Vec<Candidate>,
) {
    let namer = FunctionNamer::new(&program.hir, encoder);
    for instance in &program.instances {
        let old = format!("__cavo_f_{}", instance.definition.0);
        if !existing.contains(old.as_str()) {
            continue;
        }
        let Some(identity) = namer.instance_identity(instance) else {
            continue;
        };
        let paired = format!("__cavo_preempt_body_{}", instance.definition.0);
        if existing.contains(paired.as_str()) {
            candidates.push(Candidate::new(paired, "nopreempt", identity.clone()));
        }
        candidates.push(Candidate::new(old, "fn", identity));
    }
}

struct FunctionNamer<'a> {
    hir: &'a hir::Program,
    encoder: &'a TypeEncoder<'a>,
    internal: HashSet<hir::DefId>,
    impl_methods: HashMap<hir::DefId, usize>,
    trait_methods: HashMap<hir::DefId, hir::DefId>,
}

impl<'a> FunctionNamer<'a> {
    fn new(hir: &'a hir::Program, encoder: &'a TypeEncoder<'a>) -> Self {
        Self {
            hir,
            encoder,
            internal: hir.internal_definitions(),
            impl_methods: impl_method_map(hir),
            trait_methods: trait_method_map(hir),
        }
    }

    fn instance_identity(&self, instance: &mono::Instance) -> Option<String> {
        let mut out = String::new();
        self.write_definition_identity(instance.key.definition, &mut out)?;
        self.encoder
            .state(None, &mut out)
            .write_args(&instance.key.arguments, 0)?;
        Some(out)
    }

    fn write_definition_identity(&self, def_id: hir::DefId, out: &mut String) -> Option<()> {
        if let Some(synthetic) = self.encoder.synthetic.get(&def_id) {
            out.push_str(synthetic);
            return Some(());
        }
        if let Some(value) = self.hir.modular.function_values.get(&def_id) {
            out.push_str("fnval(");
            self.write_definition_identity(value.target, out)?;
            self.encoder
                .state(None, out)
                .write_args(&value.arguments, 0)?;
            out.push(')');
            return Some(());
        }
        if let Some(&impl_index) = self.impl_methods.get(&def_id) {
            return self.write_impl_method(impl_index, def_id, out);
        }
        if let Some(&trait_def) = self.trait_methods.get(&def_id) {
            out.push_str("trait(");
            out.push_str(&qualified(self.hir, self.encoder.symbols, trait_def));
            out.push_str(")::");
            out.push_str(self.encoder.symbols.get(self.hir.definitions[def_id].name));
            return Some(());
        }
        if !self.internal.contains(&def_id) || self.hir.modular.imported.contains_key(&def_id) {
            out.push_str("fn:");
            out.push_str(&qualified(self.hir, self.encoder.symbols, def_id));
            return Some(());
        }
        None
    }

    fn write_impl_method(
        &self,
        impl_index: usize,
        def_id: hir::DefId,
        out: &mut String,
    ) -> Option<()> {
        let implementation = &self.hir.implementations[impl_index];
        let mut state = self.encoder.state(Some(implementation.definition), out);
        state.out.push_str("impl(");
        state.write_type(implementation.target, 0)?;
        if let Some(trait_ref) = &implementation.trait_ref {
            state.out.push_str(" as ");
            state.out.push_str(&qualified(
                self.hir,
                self.encoder.symbols,
                trait_ref.definition,
            ));
            state.write_args(&trait_ref.arguments, 0)?;
        }
        state.out.push_str(")::");
        state
            .out
            .push_str(self.encoder.symbols.get(self.hir.definitions[def_id].name));
        Some(())
    }
}

fn impl_method_map(hir: &hir::Program) -> HashMap<hir::DefId, usize> {
    let mut map = HashMap::new();
    for (index, implementation) in hir.implementations.iter().enumerate() {
        for method in &implementation.methods {
            map.insert(method.implementation, index);
        }
    }
    map
}

fn trait_method_map(hir: &hir::Program) -> HashMap<hir::DefId, hir::DefId> {
    let mut map = HashMap::new();
    for declaration in &hir.traits {
        for method in &declaration.methods {
            map.insert(method.definition, declaration.definition);
        }
    }
    map
}

fn collect_drop_candidates(
    program: &mono::Program,
    encoder: &TypeEncoder<'_>,
    existing: &HashSet<&str>,
    candidates: &mut Vec<Candidate>,
) {
    for (index, glue) in program.analysis.drops.glue.iter().enumerate() {
        let old = format!("__cavo_drop_{index}");
        if !existing.contains(old.as_str()) {
            continue;
        }
        if let Some(identity) = drop_identity(encoder, glue) {
            candidates.push(Candidate::new(old, "drop", identity));
        }
    }
}

fn drop_identity(encoder: &TypeEncoder<'_>, glue: &Glue) -> Option<String> {
    let mut out = String::from("drop:");
    let mut state = encoder.state(None, &mut out);
    write_glue_kind(&mut state, &glue.kind)?;
    state.out.push(':');
    state.write_type(glue.ty, 0)?;
    Some(out)
}

fn write_glue_kind(state: &mut FormatState<'_, '_>, kind: &GlueKind) -> Option<()> {
    match kind {
        GlueKind::TaskHandle => state.out.push_str("task_handle"),
        GlueKind::Supervisor => state.out.push_str("supervisor"),
        GlueKind::Observation => state.out.push_str("observation"),
        GlueKind::Trivial => state.out.push_str("trivial"),
        GlueKind::Record(_) => state.out.push_str("record"),
        GlueKind::Array { count, .. } => {
            let _ = write!(state.out, "array:{count}");
        }
        GlueKind::SymbolicArray { count, .. } => {
            state.out.push_str("sarray:");
            state.write_const(*count, 0)?;
        }
        GlueKind::Channel { receiver, .. } => {
            state
                .out
                .push_str(if *receiver { "chan_rx" } else { "chan_tx" });
        }
        GlueKind::Mutex { .. } => state.out.push_str("mutex"),
        GlueKind::MutexGuard => state.out.push_str("mutex_guard"),
        GlueKind::Condvar => state.out.push_str("condvar"),
        GlueKind::Shared { .. } => state.out.push_str("shared"),
        GlueKind::Weak => state.out.push_str("weak"),
        GlueKind::Owned { .. } => state.out.push_str("owned"),
        GlueKind::ErasedOwned => state.out.push_str("erased_owned"),
        GlueKind::Vector { .. } => state.out.push_str("vector"),
        GlueKind::ArrayTail { count, .. } => {
            state.out.push_str("array_tail:");
            match count {
                ArrayLength::Concrete(value) => {
                    let _ = write!(state.out, "{value}");
                }
                ArrayLength::Deferred(id) => state.write_const(*id, 0)?,
            }
        }
        GlueKind::User { concrete, .. } => {
            state
                .out
                .push_str(if *concrete { "user_c" } else { "user" });
        }
        GlueKind::Destructor { concrete, .. } => {
            state
                .out
                .push_str(if *concrete { "dtor_c" } else { "dtor" });
        }
        GlueKind::Enum(_) => state.out.push_str("enum"),
        GlueKind::Manual => state.out.push_str("manual"),
        GlueKind::Parameter { .. } => return None,
    }
    Some(())
}

fn collect_string_candidates(module: &Module<'_>, candidates: &mut Vec<Candidate>) {
    for def in module
        .definitions
        .iter()
        .filter(|def| def.name.starts_with("__cavo_string_"))
    {
        if let Some((_, value)) = def.text.split_once(" = ") {
            candidates.push(Candidate::new(def.name.into(), "text", value.into()));
        }
    }
}

fn resolve_renames(
    candidates: Vec<Candidate>,
    groups: &[&str],
    indices: &BTreeMap<&str, usize>,
    taken: &HashSet<&str>,
) -> BTreeMap<String, String> {
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for candidate in &candidates {
        *counts.entry(candidate.proposed.as_str()).or_default() += 1;
    }
    // Lifetime-distinct specializations of the same concrete type share an
    // erased identity; qualify collisions by owning group and unit-local order.
    let mut local_ordinals: HashMap<(String, &str), usize> = HashMap::new();
    let resolved: Vec<(String, String)> = candidates
        .iter()
        .map(|candidate| {
            if counts.get(candidate.proposed.as_str()) == Some(&1) {
                return (candidate.old.clone(), candidate.proposed.clone());
            }
            let group = indices
                .get(candidate.old.as_str())
                .map_or("", |&index| groups[index]);
            let ordinal = *local_ordinals
                .entry((candidate.proposed.clone(), group))
                .and_modify(|n| *n += 1)
                .or_insert(0);
            let qualified = format!("{}@{group}#{ordinal}", candidate.identity);
            (
                candidate.old.clone(),
                link_name(candidate.kind, qualified.as_bytes()),
            )
        })
        .collect();
    unique_renames(resolved, taken)
}

fn collect_vtable_renames(
    module: &Module<'_>,
    existing: &HashSet<&str>,
    map: &mut BTreeMap<String, String>,
) {
    let mut candidates = Vec::new();
    for def in module
        .definitions
        .iter()
        .filter(|def| def.name.starts_with("__cavo_vtable_"))
    {
        if let Some((_, value)) = def.text.split_once(" = ") {
            let normalized = rename(value, map);
            candidates.push((def.name.into(), link_name("vtable", normalized.as_bytes())));
        }
    }
    let taken: HashSet<&str> = existing
        .iter()
        .copied()
        .chain(map.values().map(String::as_str))
        .collect();
    let accepted = unique_renames(candidates, &taken);
    map.extend(accepted);
}

fn unique_renames(
    candidates: Vec<(String, String)>,
    taken: &HashSet<&str>,
) -> BTreeMap<String, String> {
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for (_, new_name) in &candidates {
        *counts.entry(new_name.as_str()).or_default() += 1;
    }
    let keep: Vec<bool> = candidates
        .iter()
        .map(|(_, new_name)| {
            counts.get(new_name.as_str()) == Some(&1) && !taken.contains(new_name.as_str())
        })
        .collect();
    drop(counts);
    candidates
        .into_iter()
        .zip(keep)
        .filter_map(|(pair, ok)| ok.then_some(pair))
        .collect()
}

struct TypeEncoder<'a> {
    hir: &'a hir::Program,
    symbols: &'a Interner,
    synthetic: &'a HashMap<hir::DefId, String>,
}

impl<'a> TypeEncoder<'a> {
    fn new(
        hir: &'a hir::Program,
        symbols: &'a Interner,
        synthetic: &'a HashMap<hir::DefId, String>,
    ) -> Self {
        Self {
            hir,
            symbols,
            synthetic,
        }
    }

    fn state<'b>(
        &'b self,
        self_owner: Option<hir::DefId>,
        out: &'b mut String,
    ) -> FormatState<'b, 'a> {
        FormatState {
            encoder: self,
            self_owner,
            out,
        }
    }

    fn def_label(&self, def_id: hir::DefId) -> String {
        if let Some(name) = self.synthetic.get(&def_id) {
            name.clone()
        } else {
            qualified(self.hir, self.symbols, def_id)
        }
    }
}

struct FormatState<'a, 'hir> {
    encoder: &'a TypeEncoder<'hir>,
    self_owner: Option<hir::DefId>,
    out: &'a mut String,
}

impl FormatState<'_, '_> {
    fn write_args(&mut self, args: &[GenericArg], depth: usize) -> Option<()> {
        if args.is_empty() {
            return Some(());
        }
        self.out.push('<');
        for (index, &arg) in args.iter().enumerate() {
            if index > 0 {
                self.out.push(',');
            }
            match arg {
                GenericArg::Type(ty) => {
                    self.out.push_str("T:");
                    self.write_type(ty, depth + 1)?;
                }
                GenericArg::Const(id) => {
                    self.out.push_str("C:");
                    self.write_const(id, depth + 1)?;
                }
                GenericArg::Lifetime(_) => self.out.push('L'),
                GenericArg::Effect(row) => {
                    self.out.push_str("E:");
                    self.write_effect_row(row, depth + 1)?;
                }
            }
        }
        self.out.push('>');
        Some(())
    }

    fn write_type(&mut self, ty: TyId, depth: usize) -> Option<()> {
        if depth > MAX_TYPE_DEPTH {
            return None;
        }
        match self.encoder.hir.types.get(ty) {
            Ty::Error => self.out.push_str("err"),
            Ty::Void => self.out.push_str("void"),
            Ty::Bool => self.out.push_str("bool"),
            Ty::Char => self.out.push_str("char"),
            Ty::Str => self.out.push_str("str"),
            Ty::Integer { signed, bits } => self.write_integer(*signed, *bits),
            Ty::Float { bits } => {
                let _ = write!(self.out, "f{bits}");
            }
            Ty::Parameter { owner, index } => self.write_parameter(*owner, *index),
            Ty::Named {
                definition,
                arguments,
            } => {
                self.out.push_str(&self.encoder.def_label(*definition));
                self.write_args(arguments, depth + 1)?;
            }
            Ty::Dynamic {
                trait_definition,
                arguments,
            } => {
                self.out.push_str("dyn(");
                self.out
                    .push_str(&self.encoder.def_label(*trait_definition));
                self.write_args(arguments, depth + 1)?;
                self.out.push(')');
            }
            Ty::Reference { mutable, inner, .. } => {
                self.out.push_str(if *mutable { "&mut " } else { "&" });
                self.write_type(*inner, depth + 1)?;
            }
            Ty::Pointer { constant, inner } => {
                self.out
                    .push_str(if *constant { "*const " } else { "*mut " });
                self.write_type(*inner, depth + 1)?;
            }
            Ty::Array { .. } | Ty::SymbolicArray { .. } | Ty::Slice(_) => {
                self.write_sequence_type(ty, depth)?;
            }
            Ty::Function {
                parameters,
                result,
                effects,
            } => self.write_function_type(parameters, *result, effects, depth)?,
            Ty::ForAll { parameters, inner } => {
                let _ = write!(self.out, "forall({parameters},");
                self.write_type(*inner, depth + 1)?;
                self.out.push(')');
            }
        }
        Some(())
    }

    fn write_integer(&mut self, signed: bool, bits: u16) {
        let prefix = if signed { 'i' } else { 'u' };
        if bits == 0 {
            let _ = write!(self.out, "{prefix}size");
        } else {
            let _ = write!(self.out, "{prefix}{bits}");
        }
    }

    fn write_sequence_type(&mut self, ty: TyId, depth: usize) -> Option<()> {
        self.out.push('[');
        match self.encoder.hir.types.get(ty) {
            Ty::Array { inner, length } => {
                self.write_type(*inner, depth + 1)?;
                let _ = write!(self.out, ";{length}");
            }
            Ty::SymbolicArray { inner, length } => {
                self.write_type(*inner, depth + 1)?;
                self.out.push(';');
                self.write_const(*length, depth + 1)?;
            }
            Ty::Slice(inner) => self.write_type(*inner, depth + 1)?,
            _ => unreachable!("sequence type"),
        }
        self.out.push(']');
        Some(())
    }

    fn write_function_type(
        &mut self,
        parameters: &[TyId],
        result: TyId,
        effects: &CallableEffects,
        depth: usize,
    ) -> Option<()> {
        self.out.push_str("fn(");
        for (index, &param) in parameters.iter().enumerate() {
            if index > 0 {
                self.out.push(',');
            }
            self.write_type(param, depth + 1)?;
        }
        self.out.push_str(")->");
        self.write_type(result, depth + 1)?;
        let _ = write!(
            self.out,
            "[{}:{}:{}",
            effects.execution.tag(),
            effects.execution.abi(),
            u8::from(effects.bounded)
        );
        for effect in &effects.upper {
            self.out.push(',');
            self.out.push_str(effect.name());
        }
        if let Some(row) = effects.row {
            self.out.push('|');
            self.write_effect_row(row, depth + 1)?;
        }
        self.out.push(']');
        Some(())
    }

    fn write_const(&mut self, id: ConstId, depth: usize) -> Option<()> {
        if depth > MAX_TYPE_DEPTH {
            return None;
        }
        match &self.encoder.hir.types.const_term(id).kind {
            ConstKind::Value(ConstValue::Usize(value)) => {
                let _ = write!(self.out, "u{value}");
            }
            ConstKind::Value(ConstValue::Bool(value)) => {
                let _ = write!(self.out, "b{}", u8::from(*value));
            }
            ConstKind::Global(def) => {
                self.out.push_str("g:");
                self.out.push_str(&self.encoder.def_label(*def));
            }
            ConstKind::Parameter { owner, index } => self.write_parameter(*owner, *index),
            ConstKind::Unary { op, operand } => {
                let _ = write!(self.out, "un({op:?},");
                self.write_const(*operand, depth + 1)?;
                self.out.push(')');
            }
            ConstKind::Binary { op, left, right } => {
                let _ = write!(self.out, "bin({op:?},");
                self.write_const(*left, depth + 1)?;
                self.out.push(',');
                self.write_const(*right, depth + 1)?;
                self.out.push(')');
            }
            ConstKind::Call {
                definition,
                type_arguments,
                arguments,
            } => {
                self.out.push_str("call(");
                self.out.push_str(&self.encoder.def_label(*definition));
                self.write_args(type_arguments, depth + 1)?;
                for &arg in arguments {
                    self.out.push(',');
                    self.write_const(arg, depth + 1)?;
                }
                self.out.push(')');
            }
        }
        Some(())
    }

    fn write_effect_row(&mut self, row: EffectRowId, depth: usize) -> Option<()> {
        if depth > MAX_TYPE_DEPTH {
            return None;
        }
        let resolved = self.encoder.hir.types.resolved_effect_row(row);
        self.out.push('{');
        for effect in &resolved.fixed {
            self.out.push_str(effect.name());
            self.out.push(',');
        }
        for term in &resolved.terms {
            match term {
                EffectTerm::Parameter { owner, index } => self.write_parameter(*owner, *index),
                EffectTerm::Drop(ty) => {
                    self.out.push_str("drop(");
                    self.write_type(*ty, depth + 1)?;
                    self.out.push(')');
                }
            }
            self.out.push(',');
        }
        self.out.push('}');
        Some(())
    }

    fn write_parameter(&mut self, owner: hir::DefId, index: u32) {
        if self.self_owner == Some(owner) {
            let _ = write!(self.out, "self_p({index})");
            return;
        }
        let _ = write!(self.out, "p({},{index})", self.encoder.def_label(owner));
    }
}
