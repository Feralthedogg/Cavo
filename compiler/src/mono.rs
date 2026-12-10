//! HIR specialization before MIR optimization. Concrete bodies are lowered
//! afresh, so this API never silently discards an optimized MIR input.

mod callables;
mod function;
mod function_values;
mod glue;
mod intrinsics;
pub(crate) mod native;
mod types;

use crate::{
    ctfe,
    external::SummaryReport,
    hir, layout, mir,
    source::{SourceMap, Span},
    symbol::Interner,
    types::{GenericArg, GenericParamKind, Region, TyId},
};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    fmt,
    fmt::Write,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InstanceKey {
    pub definition: hir::DefId,
    pub arguments: Vec<GenericArg>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InstanceId(pub u32);
#[derive(Clone, Debug)]
pub struct Instance {
    pub key: InstanceKey,
    pub definition: hir::DefId,
}
#[derive(Clone, Debug)]
pub struct DropInstance {
    pub ty: TyId,
    pub instance: InstanceId,
}
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub instances: usize,
    pub instances_per_definition: usize,
    pub instructions: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            instances: 100_000,
            instances_per_definition: 1024,
            instructions: 1_000_000,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub target: layout::TargetLayout,
    pub constants: ctfe::Limits,
    pub limits: Limits,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            target: layout::TargetLayout::LP64,
            constants: ctfe::Limits::default(),
            limits: Limits::default(),
        }
    }
}
pub struct Context<'a> {
    pub symbols: &'a Interner,
    pub sources: &'a SourceMap,
    pub external: &'a [SummaryReport],
}
#[derive(Debug)]
pub struct Program {
    pub external: Vec<SummaryReport>,
    pub call_sites: std::collections::BTreeMap<(crate::source::FileId, u32), String>,
    pub hir: hir::Program,
    pub mir: mir::Program,
    pub instances: Vec<Instance>,
    pub roots: Vec<InstanceId>,
    pub drop_instances: Vec<DropInstance>,
    pub layouts: layout::Table,
    pub analysis: mir::Analysis,
}
#[derive(Clone, Debug)]
pub struct Error {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
}
impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str(&self.message)
    }
}
impl std::error::Error for Error {}

/// All source bodies without type/constant parameters are useful default roots.
/// Lifetime binders remain universal; they do not create machine-code instances.
pub fn default_roots(program: &hir::Program) -> Vec<InstanceKey> {
    program
        .functions
        .iter()
        .filter_map(|function| {
            let definition = &program.definitions[function.definition];
            if definition
                .generic_parameter_kinds
                .iter()
                .any(|kind| *kind != GenericParamKind::Lifetime)
            {
                return None;
            }
            let arguments = program
                .types
                .generic_parameters(function.definition)
                .iter()
                .map(|(name, _)| {
                    GenericArg::Lifetime(Region::Named {
                        owner: function.definition,
                        name: *name,
                    })
                })
                .collect();
            Some(InstanceKey {
                definition: function.definition,
                arguments,
            })
        })
        .collect()
}

pub fn instantiate(
    source: &hir::Program,
    roots: &[InstanceKey],
    context: Context<'_>,
    options: Options,
) -> Result<Program, Error> {
    instantiate_with_liveness(
        source,
        roots,
        context,
        options,
        None,
        mir::ReportLifetime::Detached,
    )
}

pub(crate) fn instantiate_with_liveness(
    source: &hir::Program,
    roots: &[InstanceKey],
    context: Context<'_>,
    options: Options,
    liveness: Option<&mir::LivenessSeed>,
    lifetime: mir::ReportLifetime,
) -> Result<Program, Error> {
    prepare_concrete(source, roots, &context, options, &BTreeSet::new(), None)?
        .into_program(context, lifetime, liveness)
}

#[derive(Clone, Copy)]
pub(crate) enum ImageInstance {
    Function,
    Destructor,
}

pub(crate) type InstanceProvider<'a> =
    dyn Fn(&hir::Program, &InstanceKey) -> Option<ImageInstance> + 'a;

/// The concrete HIR, MIR, and layouts used by both source checks and emission.
pub(crate) struct Concrete {
    hir: hir::Program,
    mir: mir::Program,
    instances: Vec<Instance>,
    roots: Vec<InstanceId>,
    drop_instances: Vec<DropInstance>,
    layouts: layout::Table,
}

pub(crate) fn prepare_concrete(
    source: &hir::Program,
    roots: &[InstanceKey],
    context: &Context<'_>,
    options: Options,
    linked: &BTreeSet<hir::DefId>,
    provider: Option<&InstanceProvider<'_>>,
) -> Result<Concrete, Error> {
    let span = fallback(source);
    source
        .validate()
        .map_err(|error| problem(span, "E-MONO-INPUT", error.to_string()))?;
    if options.constants.pointer_bits != options.target.pointer_bits {
        return Err(problem(
            span,
            "E-MONO-TARGET",
            "constant evaluation and layout targets disagree",
        ));
    }
    let mut builder = Builder::new(source, options, linked, provider);
    let roots = builder.expand_roots(roots)?;
    lower_concrete(builder, roots, context)
}

pub(crate) struct BorrowInstances {
    pub mir: mir::Program,
    pub report: mir::borrow::Report,
    pub roots: Vec<hir::DefId>,
}

/// Analyze the exact instances of the selected source roots.
pub(crate) fn analyze_borrow_roots(
    source: &hir::Program,
    roots: &[InstanceKey],
    external: &[SummaryReport],
) -> Option<BorrowInstances> {
    let linked = BTreeSet::new();
    let mut builder = Builder::new(source, Options::default(), &linked, None);
    let roots = builder.expand_roots(roots).ok()?;
    let hir = &mut builder.program;
    let mir = lower_specialized_mir(hir).ok()?;
    let report = mir::borrow::analyze_validated(&mir, hir, external);
    let roots = roots
        .into_iter()
        .map(|id| builder.instances[id.0 as usize].definition)
        .collect();
    Some(BorrowInstances { mir, report, roots })
}

fn lower_concrete(
    builder: Builder<'_>,
    roots: Vec<InstanceId>,
    context: &Context<'_>,
) -> Result<Concrete, Error> {
    let Builder {
        program: mut hir,
        instances,
        drop_instances,
        options,
        ..
    } = builder;
    let mir = lower_specialized_mir(&mut hir)?;
    let layouts = concrete_layouts(&mir, &mut hir, options.target, context)?;
    Ok(Concrete {
        hir,
        mir,
        instances,
        roots,
        drop_instances,
        layouts,
    })
}

fn lower_specialized_mir(hir: &mut hir::Program) -> Result<mir::Program, Error> {
    let span = fallback(hir);
    hir.validate()
        .map_err(|error| problem(span, "E-MONO-VERIFY", error.to_string()))?;
    let mir =
        mir::lower(hir).map_err(|error| problem(error.span, "E-MONO-LOWER", error.message))?;
    mir.validate(hir).map_err(|error| {
        if let Some(diagnostic) = error.user_diagnostic(span) {
            problem(diagnostic.primary, diagnostic.code, diagnostic.message)
        } else {
            problem(span, "E-MONO-VERIFY", error.to_string())
        }
    })?;
    Ok(mir)
}

fn concrete_layouts(
    mir: &mir::Program,
    hir: &mut hir::Program,
    target: layout::TargetLayout,
    context: &Context<'_>,
) -> Result<layout::Table, Error> {
    let mut layout_roots = storage_types(mir, hir)?;
    for role in hir.contracts.intrinsics.values() {
        use crate::{contracts::Intrinsic, std_scalar::ScalarOp};
        match *role {
            Intrinsic::Scalar(ScalarOp::LayoutType { ty, .. }) => layout_roots.push(ty),
            Intrinsic::Scalar(ScalarOp::DescribeType { ty, query })
                if query.needs_layout()
                    && matches!(hir.types.get(ty), crate::types::Ty::Named { .. }) =>
            {
                layout_roots.push(ty);
            }
            _ => {}
        }
    }
    layout::compute(hir, target, context.symbols, context.sources, &layout_roots).map_err(|error| {
        problem(
            error.span.unwrap_or_else(|| fallback(hir)),
            "E-LAYOUT",
            error.message,
        )
    })
}

impl Concrete {
    pub(crate) fn into_program(
        mut self,
        context: Context<'_>,
        lifetime: mir::ReportLifetime,
        liveness: Option<&mir::LivenessSeed>,
    ) -> Result<Program, Error> {
        let span = fallback(&self.hir);
        let borrow_check = liveness.map_or(mir::BorrowCheck::Shared, |seed| {
            mir::BorrowCheck::Handoff(mir::LivenessHandoff::Reuse(seed))
        });
        let analysis = mir::analyze(
            &self.mir,
            &mut self.hir,
            context.symbols,
            context.external,
            context.sources,
            lifetime,
            borrow_check,
        )
        .map_err(|error| analysis_error(span, error))?;
        require_concrete_analysis(&analysis, span)?;
        Ok(Program {
            external: context.external.to_vec(),
            call_sites: call_sites(&self.mir, context.sources),
            hir: self.hir,
            mir: self.mir,
            instances: self.instances,
            roots: self.roots,
            drop_instances: self.drop_instances,
            layouts: self.layouts,
            analysis,
        })
    }

    pub(crate) fn check_frames(
        &mut self,
        context: &Context<'_>,
    ) -> Result<mir::BoundAnalysis<'_>, Error> {
        let span = fallback(&self.hir);
        let analysis = mir::analyze_for_frames(
            &self.mir,
            &mut self.hir,
            context.symbols,
            context.external,
            context.sources,
        )
        .map_err(|error| analysis_error(span, error))?;
        require_concrete_analysis(analysis.analysis(), span)?;
        Ok(analysis)
    }
}

fn analysis_error(span: Span, error: mir::AnalysisError) -> Error {
    problem(error.span.unwrap_or(span), error.code, error.message)
}

fn require_concrete_analysis(analysis: &mir::Analysis, span: Span) -> Result<(), Error> {
    let mut diagnostics = Vec::new();
    analysis.diagnostics(&mut diagnostics);
    if let Some(error) = diagnostics.into_iter().next() {
        return Err(problem(error.primary, error.code, error.message));
    }
    analysis
        .drops
        .require_concrete()
        .map_err(|error| problem(span, "E-MONO-DROP", error.to_string()))
}

fn call_sites(
    mir: &mir::Program,
    sources: &SourceMap,
) -> std::collections::BTreeMap<(crate::source::FileId, u32), String> {
    mir.functions
        .iter()
        .flat_map(|body| &body.blocks)
        .filter_map(|block| {
            if !matches!(block.terminator, mir::Terminator::Call { .. }) {
                return None;
            }
            let source = sources.file(block.span.file);
            let (line, column) = source.location(block.span.start);
            Some((
                (block.span.file, block.span.start),
                format!("{}:{line}:{column}", source.path.display()),
            ))
        })
        .collect()
}

fn storage_types(program: &mir::Program, hir: &mut hir::Program) -> Result<Vec<TyId>, Error> {
    use crate::types::Ty;
    let properties = crate::hir::properties::Structural::compute(hir);
    let mut seen = HashSet::new();
    let mut roots = Vec::new();
    let mut pending = storage_seeds(program);
    for definition in &hir.definitions {
        if definition.foreign_abi.as_deref() == Some("C")
            && let Ty::Function {
                parameters, result, ..
            } = hir.types.get(definition.ty)
        {
            pending.extend(
                parameters
                    .iter()
                    .copied()
                    .chain([*result])
                    .map(|ty| (ty, definition.span, 0)),
            );
        }
    }
    while let Some((ty, span, depth)) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if depth >= 128 || seen.len() > 200_000 {
            return Err(problem(
                span,
                "E-MONO-LIMIT",
                "concrete storage layout closure exceeds its type budget",
            ));
        }
        types::require_concrete(&hir.types, ty)
            .map_err(|message| problem(span, "E-MONO-TYPE", message))?;
        if !matches!(
            hir.types.get(ty),
            Ty::Str | Ty::Slice(_) | Ty::Dynamic { .. }
        ) {
            roots.push(ty);
        }
        // A pointer's own layout does not resolve its referent. Native place
        // projections and Drop glue also require the concrete referenced shape.
        match hir.types.get(ty) {
            Ty::Reference { inner, .. }
            | Ty::Pointer { inner, .. }
            | Ty::Array { inner, .. }
            | Ty::SymbolicArray { inner, .. }
            | Ty::Slice(inner) => {
                pending.push((*inner, span, depth + 1));
            }
            Ty::Named { .. } => {
                if let Some(fields) = properties.fields(ty) {
                    pending.extend(fields.iter().map(|&ty| (ty, span, depth + 1)));
                    continue;
                }
                let Some(variants) = properties.enum_variants(ty) else {
                    continue;
                };
                for &variant in variants {
                    let Some(fields) = properties.variant_fields(ty, variant) else {
                        continue;
                    };
                    pending.extend(fields.iter().map(|&ty| (ty, span, depth + 1)));
                }
            }
            _ => {}
        }
    }
    Ok(roots)
}

fn storage_seeds(program: &mir::Program) -> Vec<(TyId, Span, usize)> {
    let mut seeds = Vec::new();
    for body in &program.functions {
        for block in &body.blocks {
            if let mir::Terminator::Spawn {
                child_result,
                capture_type,
                ..
            } = block.terminator
            {
                seeds.push((child_result, block.span, 0));
                seeds.push((capture_type, block.span, 0));
            }
        }
        seeds.extend(body.locals.iter().map(|local| (local.ty, local.span, 0)));
        for block in &body.blocks {
            // Call ABI references can carry different lifetime identities from
            // argument locals even though their physical storage shape agrees.
            let parameters = match &block.terminator {
                mir::Terminator::Call {
                    parameter_types, ..
                }
                | mir::Terminator::DynCall {
                    parameter_types, ..
                }
                | mir::Terminator::Spawn {
                    parameter_types, ..
                } => parameter_types,
                _ => continue,
            };
            seeds.extend(parameters.iter().map(|&ty| (ty, block.span, 0)));
        }
    }
    seeds
}

struct Builder<'a> {
    source: &'a hir::Program,
    linked: &'a BTreeSet<hir::DefId>,
    provider: Option<&'a InstanceProvider<'a>>,
    provided: HashSet<InstanceId>,
    program: hir::Program,
    options: Options,
    source_bodies: Vec<Option<usize>>,
    record_indices: Vec<Option<usize>>,
    enum_indices: Vec<Option<usize>>,
    instances: Vec<Instance>,
    indices: HashMap<InstanceKey, InstanceId>,
    intrinsic_instances: HashMap<InstanceKey, hir::DefId>,
    counts: Vec<usize>,
    mappings: Vec<types::Mapping>,
    drop_types: HashSet<TyId>,
    drop_instances: Vec<DropInstance>,
    remaining: usize,
}
impl<'a> Builder<'a> {
    fn new(
        source: &'a hir::Program,
        options: Options,
        linked: &'a BTreeSet<hir::DefId>,
        provider: Option<&'a InstanceProvider<'a>>,
    ) -> Self {
        let mut source_bodies = vec![None; source.definitions.len()];
        for (index, function) in source.functions.iter().enumerate() {
            source_bodies[function.definition.0 as usize] = Some(index);
        }
        let mut record_indices = vec![None; source.definitions.len()];
        let mut enum_indices = vec![None; source.definitions.len()];
        for (index, record) in source.records.iter().enumerate() {
            record_indices[record.definition.0 as usize] = Some(index);
        }
        for (index, enumeration) in source.enums.iter().enumerate() {
            enum_indices[enumeration.definition.0 as usize] = Some(index);
        }
        // This is the owned output snapshot. Every instantiated body subsequently
        // moves into it once; fixed-point iterations do not clone source graphs.
        let program = source.clone_with_bodies(Vec::new());
        Self {
            source,
            linked,
            provider,
            provided: HashSet::new(),
            program,
            options,
            source_bodies,
            record_indices,
            enum_indices,
            instances: Vec::new(),
            indices: HashMap::new(),
            intrinsic_instances: HashMap::new(),
            counts: vec![0; source.definitions.len()],
            mappings: Vec::new(),
            drop_types: HashSet::new(),
            drop_instances: Vec::new(),
            remaining: options.limits.instructions,
        }
    }
    fn enqueue(&mut self, mut key: InstanceKey) -> Result<InstanceId, Error> {
        let source = self
            .source
            .definitions
            .get(key.definition.0 as usize)
            .ok_or_else(|| {
                problem(
                    fallback(self.source),
                    "E-MONO-ROOT",
                    "instance names an invalid definition",
                )
            })?;
        self.normalize_key(&mut key)?;
        if let Some(&id) = self.indices.get(&key) {
            return Ok(id);
        }
        let from_image = self
            .provider
            .and_then(|provide| provide(&self.program, &key));
        let linked = from_image.is_some() || self.linked.contains(&key.definition);
        if !linked && self.source_bodies[key.definition.0 as usize].is_none() {
            return Err(problem(
                source.span,
                "E-MONO-ROOT",
                "instance has no source function body",
            ));
        }
        self.check_budget(&key, linked)?;
        let (definition, mapping) = self.create_definition(&key)?;
        if linked {
            self.copy_modular_contract(key.definition, definition, &key.arguments)?;
            self.program
                .modular
                .imported
                .insert(definition, "checked native instance".into());
        }
        if matches!(from_image, Some(ImageInstance::Destructor)) {
            self.program.modular.image_drops.insert(definition);
        }
        let id = InstanceId(self.instances.len() as u32);
        if linked {
            self.provided.insert(id);
        }
        self.counts[key.definition.0 as usize] += 1;
        self.indices.insert(key.clone(), id);
        self.instances.push(Instance { key, definition });
        self.mappings.push(mapping);
        Ok(id)
    }
    fn normalize_key(&mut self, key: &mut InstanceKey) -> Result<(), Error> {
        let source = &self.source.definitions[key.definition];
        if source.generic_parameter_kinds.len() != key.arguments.len() {
            return Err(problem(
                source.span,
                "E-MONO-ARGUMENT",
                "generic instance argument count mismatch",
            ));
        }
        self.normalize_arguments(key)?;
        if source
            .generic_parameter_kinds
            .iter()
            .all(|kind| *kind == GenericParamKind::Lifetime)
        {
            key.arguments = self
                .source
                .types
                .generic_parameters(key.definition)
                .iter()
                .map(|(name, _)| {
                    GenericArg::Lifetime(Region::Named {
                        owner: key.definition,
                        name: *name,
                    })
                })
                .collect();
        }
        hir::traits::validate_arguments(&mut self.program, key.definition, &key.arguments)
            .map_err(|error| problem(source.span, "E-MONO-BOUND", error.to_string()))?;
        ctfe::check_assertions(
            &mut self.program,
            key.definition,
            &key.arguments,
            self.options.constants,
        )
        .map_err(|error| problem(error.span, error.code, error.message))
    }
    fn normalize_arguments(&mut self, key: &mut InstanceKey) -> Result<(), Error> {
        let source = &self.source.definitions[key.definition];
        let mut mapping = types::Mapping::default();
        let substitution = types::Substitution {
            owner: key.definition,
            arguments: &[],
            destination: key.definition,
        };
        let mut mapper = types::Mapper::new(
            &mut self.program,
            substitution,
            self.options.constants,
            &mut mapping,
        );
        for (argument, kind) in key
            .arguments
            .iter_mut()
            .zip(&source.generic_parameter_kinds)
        {
            if !types::kind_matches(*argument, *kind) {
                return Err(problem(
                    source.span,
                    "E-MONO-ARGUMENT",
                    "generic instance argument kind mismatch",
                ));
            }
            *argument = mapper
                .normalize_argument(*argument)
                .map_err(|message| problem(source.span, "E-MONO-ARGUMENT", message))?;
        }
        Ok(())
    }
    fn check_budget(&mut self, key: &InstanceKey, linked: bool) -> Result<(), Error> {
        let definition = &self.source.definitions[key.definition];
        if self.instances.len() >= self.options.limits.instances
            || self.counts[key.definition.0 as usize]
                >= self.options.limits.instances_per_definition
        {
            return Err(problem(
                definition.span,
                "E-MONO-LIMIT",
                "generic instantiation count limit exceeded",
            ));
        }
        let cost = if linked {
            1
        } else {
            let function =
                &self.source.functions[self.source_bodies[key.definition.0 as usize].unwrap()];
            function
                .expressions
                .len()
                .saturating_add(function.statements.len())
                .saturating_add(function.locals.len())
                .saturating_add(1)
        };
        self.remaining = self.remaining.checked_sub(cost).ok_or_else(|| {
            problem(
                definition.span,
                "E-MONO-LIMIT",
                "monomorphized instruction budget exceeded",
            )
        })?;
        Ok(())
    }
    fn create_definition(
        &mut self,
        key: &InstanceKey,
    ) -> Result<(hir::DefId, types::Mapping), Error> {
        let mut declaration = self.source.definitions[key.definition].clone();
        let specialized = declaration
            .generic_parameter_kinds
            .iter()
            .any(|kind| *kind != GenericParamKind::Lifetime);
        let id = if specialized {
            hir::DefId(self.program.definitions.len() as u32)
        } else {
            key.definition
        };
        if specialized {
            self.program.definitions.push(declaration.clone());
        }
        let mut mapping = types::Mapping::default();
        declaration.ty = self.declaration_types(key, id, declaration.ty, &mut mapping)?;
        declaration
            .generic_parameter_kinds
            .retain(|kind| *kind == GenericParamKind::Lifetime);
        declaration.type_parameter_count = 0;
        declaration.bounds.clear();
        self.program.definitions[id] = declaration;
        let parameters: Vec<_> = self
            .source
            .types
            .generic_parameters(key.definition)
            .iter()
            .copied()
            .filter(|(_, kind)| *kind == GenericParamKind::Lifetime)
            .collect();
        self.program
            .types
            .register_generic_parameters(id, &parameters);
        if specialized {
            let module = self.program.definitions[id].module;
            self.program.modules[module].definitions.push(id);
        }
        Ok((id, mapping))
    }

    fn declaration_types(
        &mut self,
        key: &InstanceKey,
        destination: hir::DefId,
        ty: TyId,
        mapping: &mut types::Mapping,
    ) -> Result<TyId, Error> {
        let span = self.source.definitions[key.definition].span;
        let signature = self
            .program
            .types
            .generalize_callable(ty, key.definition)
            .ok_or_else(|| problem(span, "E-MONO-TYPE", "callable binder limit exceeded"))?;
        let mut mapper = types::Mapper::new(
            &mut self.program,
            types::Substitution {
                owner: key.definition,
                arguments: &key.arguments,
                destination,
            },
            self.options.constants,
            mapping,
        );
        let declaration = mapper
            .ty(ty)
            .map_err(|message| problem(span, "E-MONO-TYPE", message))?;
        let signature = mapper
            .ty(signature)
            .map_err(|message| problem(span, "E-MONO-TYPE", message))?;
        mapper
            .program
            .types
            .register_declaration_callable(destination, declaration, signature);
        Ok(declaration)
    }
    fn expand_roots(&mut self, roots: &[InstanceKey]) -> Result<Vec<InstanceId>, Error> {
        let roots = roots
            .iter()
            .cloned()
            .map(|key| self.enqueue(key))
            .collect::<Result<_, _>>()?;
        self.expand()?;
        Ok(roots)
    }

    fn expand(&mut self) -> Result<(), Error> {
        let mut index = 0;
        while index < self.instances.len() {
            let instance = self.instances[index].clone();
            if self.provided.contains(&InstanceId(index as u32)) {
                index += 1;
                continue;
            }
            let source_index =
                self.source_bodies[instance.key.definition.0 as usize].expect("queued source body");
            let source = self.source;
            let mut mapping = std::mem::take(&mut self.mappings[index]);
            let function = self.instantiate_function(
                &source.functions[source_index],
                &instance,
                &mut mapping,
            )?;
            self.mappings[index] = mapping;
            self.enqueue_drop_glue(&function)?;
            self.program.functions.push(function);
            index += 1;
        }
        Ok(())
    }
}

impl Program {
    pub fn dump(&self, symbols: &Interner) -> String {
        let mut output = String::new();
        self.write_dump(symbols, &mut output)
            .expect("writing to a String is infallible");
        output
    }

    pub(crate) fn write_dump(&self, symbols: &Interner, output: &mut impl Write) -> fmt::Result {
        writeln!(
            output,
            "cavoite monomorphized HIR/MIR / no native code generated"
        )?;
        for (index, instance) in self.instances.iter().enumerate() {
            writeln!(
                output,
                "  instance i{index}: source #{} {:?} -> definition #{}",
                instance.key.definition.0, instance.key.arguments, instance.definition.0
            )?;
        }
        for layout in &self.layouts.entries {
            let ty = self
                .hir
                .types
                .display(layout.ty, symbols, &self.hir.definitions);
            writeln!(
                output,
                "  layout {ty}: size={} align={} {:?}",
                layout.size, layout.alignment, layout.kind
            )?;
        }
        for drop in &self.drop_instances {
            writeln!(
                output,
                "  user Drop ty{} -> instance i{}",
                drop.ty.0, drop.instance.0
            )?;
        }
        self.mir.write_dump(&self.hir, symbols, output)?;
        self.analysis.write_dump(output)
    }
}

fn fallback(program: &hir::Program) -> Span {
    program
        .definitions
        .first()
        .map_or(Span::new(crate::source::FileId(0), 0, 0), |definition| {
            definition.span
        })
}
fn problem(span: Span, code: &'static str, message: impl Into<String>) -> Error {
    Error {
        code,
        span,
        message: message.into(),
    }
}
