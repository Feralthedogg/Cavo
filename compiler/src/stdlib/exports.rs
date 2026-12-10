//! Select standard functions for a fixed native provider. The ordinary native
//! library emitter is still the final authority for the concrete call closure.
use crate::{
    Compilation,
    hir::{self, ExprKind},
    mir::{
        self, Operand, Terminator,
        drop::{self, GlueId, GlueKind},
    },
    mono,
    types::Ty,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Provider {
    pub hir: hir::Program,
    pub roots: Vec<mono::InstanceKey>,
    pub image: BTreeSet<hir::DefId>,
    pub liveness: Option<crate::mir::LivenessSeed>,
}

pub(crate) fn library(
    library: super::interface::Library,
    compilation: &mut Compilation,
) -> Result<Provider, String> {
    let mut recorder = crate::mir::LivenessRecorder::default();
    let checked = compilation
        .check_package_interface(Some(&mut recorder))
        .ok_or_else(|| {
            compilation.diagnostics.first().map_or_else(
                || "bundled standard library check failed".into(),
                |diag| {
                    format!(
                        "bundled standard library check failed ({}: {})",
                        diag.code, diag.message
                    )
                },
            )
        })?;
    verify_assumptions(compilation)?;
    let mut hir = checked.hir;
    let mir = checked.mir;
    let frames = checked.frames?;
    let files = compilation
        .stdlib_files
        .iter()
        .copied()
        .filter(|&file| {
            let path = &compilation.sources.file(file).path;
            library
                .sources()
                .any(|(name, _)| path == std::path::Path::new(name))
        })
        .collect();
    let concrete = library
        .uses_concrete_proofs()
        .then(|| concrete_database(compilation, &hir, &files))
        .transpose()?;
    let proofs = concrete.as_ref().map(concrete_proofs);
    let mut exported = crate::modular::capsule::bundled_exports(
        compilation,
        &hir,
        &frames,
        &files,
        proofs.as_ref(),
    )?;
    let (blocked, image) = if let Some(program) = concrete {
        keep_address_targets(&hir, &mut exported);
        database_image(&hir, &exported, &program)
    } else {
        let drops = &compilation
            .mir_analysis
            .as_ref()
            .expect("checked MIR")
            .drops;
        (image_functions(&hir, &mir, drops), BTreeSet::new())
    };
    if !image.is_empty() {
        let proof = super::identity().to_string();
        for &id in &image {
            // The SDK object calls a certified declaration. Its implementation
            // and any specialized cleanup tables are emitted by the executable.
            hir.modular.imported.insert(id, proof.clone());
        }
    }
    let roots = mono::default_roots(&hir)
        .into_iter()
        .filter(|root| exported.contains(&root.definition) && !blocked.contains(&root.definition))
        .collect();
    let liveness = recorder.finish(mir);
    Ok(Provider {
        hir,
        roots,
        image,
        liveness,
    })
}

/// Return template definition IDs on both sides. The concrete graph uses a
/// different ID space even for methods without type parameters.
fn database_image(
    hir: &hir::Program,
    exported: &BTreeSet<hir::DefId>,
    program: &mono::Program,
) -> (BTreeSet<hir::DefId>, BTreeSet<hir::DefId>) {
    // Private callers can refine their memory transformer from the full body.
    // Calls returning into the executable use the public declaration contract.
    let boundaries: BTreeSet<_> = exported
        .iter()
        .copied()
        .filter(|&id| hir.definitions[id].visibility == crate::syntax::ast::Visibility::Public)
        .collect();
    let concrete_boundaries = program
        .instances
        .iter()
        .filter(|i| boundaries.contains(&i.key.definition))
        .map(|i| i.definition)
        .collect();
    let concrete_image = context_uses(
        &program.hir,
        &program.mir,
        &program.analysis.drops,
        ImageContext::Database,
    )
    .transitive_closure(&concrete_boundaries);
    let blocked = program
        .instances
        .iter()
        .filter(|i| concrete_image.contains(&i.definition))
        .map(|i| i.key.definition)
        .collect();
    let entries = boundaries.intersection(&blocked).copied().collect();
    (blocked, entries)
}

/// Even a non-generic DB method can call a generic container whose template
/// borrow summary is incomplete. Check its closed instances once in the SDK.
/// Keep the declaration's independent frame, effects and memory checks.
fn concrete_database(
    compilation: &Compilation,
    hir: &hir::Program,
    files: &BTreeSet<crate::source::FileId>,
) -> Result<mono::Program, String> {
    let roots = mono::default_roots(hir)
        .into_iter()
        .filter(|root| {
            let id = root.definition;
            files.contains(&hir.definitions[id].span.file)
                && hir.modular.functions.get(&id).is_some_and(|c| c.explicit)
        })
        .collect::<Vec<_>>();
    mono::instantiate(
        hir,
        &roots,
        mono::Context {
            symbols: &compilation.symbols,
            sources: &compilation.sources,
            external: &[],
        },
        mono::Options::default(),
    )
    .map_err(|error| error.to_string())
}

pub(crate) fn concrete_proofs(program: &mono::Program) -> BTreeSet<hir::DefId> {
    let analysis = &program.analysis;
    let established: BTreeSet<_> = analysis
        .borrows
        .summaries
        .iter()
        .filter(|s| {
            s.complete
                && !s.limited
                && s.assumptions.is_empty()
                && analysis.borrows.declared_complete.contains(&s.definition)
        })
        .map(|s| s.definition)
        .collect();
    program
        .roots
        .iter()
        .filter_map(|id| {
            let instance = &program.instances[id.0 as usize];
            established
                .contains(&instance.definition)
                .then_some(instance.key.definition)
        })
        .collect()
}

/// An erased target is compared or invoked by its actual managed address.
/// The consumer must be able to emit the local body and its dispatch table.
pub(crate) fn keep_address_targets(hir: &hir::Program, exports: &mut BTreeSet<hir::DefId>) {
    exports.retain(|&id| {
        let Some(signature) = hir.types.callable(hir.definitions[id].ty) else {
            return false;
        };
        let Ty::Function {
            parameters, result, ..
        } = hir.types.get(signature)
        else {
            return false;
        };
        !parameters
            .iter()
            .chain([result])
            .any(|&ty| image_value(hir, ty))
    });
    for function in &hir.functions {
        let direct: BTreeSet<_> = function
            .expressions
            .iter()
            .filter_map(|expr| {
                if let ExprKind::Call { callee, .. } = expr.kind {
                    Some(callee.0 as usize)
                } else {
                    None
                }
            })
            .collect();
        for (i, expr) in function.expressions.iter().enumerate() {
            if let ExprKind::Definition(id) = expr.kind
                && !direct.contains(&i)
            {
                exports.remove(&id);
            }
        }
    }
    for value in hir.modular.function_values.values() {
        exports.remove(&value.target);
    }
    for slot in hir.vtables.iter().flat_map(|table| &table.slots) {
        exports.remove(&slot.implementation);
    }
}

// A trait object or function address must keep the image's dispatch targets
// when it is forwarded through a DB helper as well as when it is invoked.
fn image_value(hir: &hir::Program, ty: crate::types::TyId) -> bool {
    match hir.types.get(ty) {
        Ty::Dynamic { .. } | Ty::Function { .. } => true,
        Ty::Reference { inner, .. }
        | Ty::Pointer { inner, .. }
        | Ty::ForAll { inner, .. }
        | Ty::Array { inner, .. }
        | Ty::SymbolicArray { inner, .. }
        | Ty::Slice(inner) => image_value(hir, *inner),
        Ty::Named { arguments, .. } => arguments
            .iter()
            .filter_map(|a| a.ty())
            .any(|ty| image_value(hir, ty)),
        _ => false,
    }
}

fn verify_assumptions(compilation: &Compilation) -> Result<(), String> {
    let analysis = compilation.mir_analysis.as_ref().expect("checked MIR");
    if !compilation.warnings.is_empty()
        || analysis
            .contracts
            .dependencies
            .values()
            .any(|set| !set.is_empty())
    {
        return Err(
            "bundled standard library requires source diagnostics or external assumptions".into(),
        );
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Dependency {
    Function(hir::DefId),
    Cleanup(GlueId),
}

#[derive(Default)]
struct ContextUses {
    dependents: BTreeMap<Dependency, Vec<Dependency>>,
    requires_image: Vec<Dependency>,
}

pub(crate) fn image_functions(
    hir: &hir::Program,
    mir: &mir::Program,
    drops: &drop::Program,
) -> BTreeSet<hir::DefId> {
    context_uses(hir, mir, drops, ImageContext::Local).transitive_closure(&BTreeSet::new())
}

pub(crate) fn image_functions_with_reclaim(program: &mono::Program) -> BTreeSet<hir::DefId> {
    context_uses(
        &program.hir,
        &program.mir,
        &program.analysis.drops,
        ImageContext::ImportReclaim,
    )
    .transitive_closure(&BTreeSet::new())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ImageContext {
    Local,
    Database,
    ImportReclaim,
}

fn context_uses(
    hir: &hir::Program,
    mir: &mir::Program,
    drops: &drop::Program,
    context: ImageContext,
) -> ContextUses {
    let mut uses = ContextUses::default();
    for (definition, role) in &hir.contracts.intrinsics {
        let local = crate::task_local::uses_context(*role)
            && (context != ImageContext::Database
                || (*role == crate::contracts::Intrinsic::LocalSet
                    && match hir.types.get(hir.definitions[*definition].ty) {
                        Ty::Function { parameters, .. } => parameters.get(1).is_none_or(|&ty| {
                            drops
                                .value_glue(ty)
                                .is_some_and(|id| !matches!(drops.glue(id).kind, GlueKind::Trivial))
                        }),
                        _ => true,
                    }));
        if local || crate::supervised::intrinsic(*role) {
            uses.requires_image.push(Dependency::Function(*definition));
        }
    }
    for (index, glue) in drops.glue.iter().enumerate() {
        if context == ImageContext::ImportReclaim
            && matches!(glue.kind, GlueKind::Supervisor | GlueKind::Observation)
        {
            continue;
        }
        uses.cleanup(GlueId(index as u32), &glue.kind);
    }
    for body in &drops.functions {
        let user = Dependency::Function(body.definition);
        for flag in &body.flags {
            uses.add(user, Dependency::Cleanup(flag.glue));
        }
    }
    for body in &mir.functions {
        uses.body(hir, body, drops);
    }
    for function in &hir.functions {
        if function
            .expressions
            .iter()
            .any(|expr| matches!(expr.kind, ExprKind::DynCoerce { .. }))
            || function
                .locals
                .iter()
                .any(|local| image_value(hir, local.ty))
        {
            uses.requires_image
                .push(Dependency::Function(function.definition));
        }
    }
    uses
}

impl ContextUses {
    fn add(&mut self, user: Dependency, requirement: Dependency) {
        self.dependents.entry(requirement).or_default().push(user);
    }

    fn body(&mut self, hir: &hir::Program, body: &mir::Body, drops: &drop::Program) {
        let user = Dependency::Function(body.definition);
        for block in &body.blocks {
            match &block.terminator {
                Terminator::Call {
                    callee: Operand::Function { definition, .. },
                    type_arguments,
                    ..
                } => {
                    self.add(user, Dependency::Function(*definition));
                    if hir
                        .contracts
                        .intrinsics
                        .get(definition)
                        .is_some_and(|&role| crate::vector::drops_elements(role))
                        && let Some(ty) =
                            crate::vector::call_element(hir, *definition, type_arguments)
                    {
                        self.drop_type(user, ty, drops);
                    }
                }
                Terminator::Spawn {
                    callee: Operand::Function { definition, .. },
                    child_result,
                    ..
                } => {
                    // The executable runs the finalizer for every task, including
                    // children whose callees install a task-local indirectly.
                    self.requires_image.push(user);
                    self.add(user, Dependency::Function(*definition));
                    self.drop_type(user, *child_result, drops);
                }
                Terminator::Call { .. } | Terminator::Spawn { .. } | Terminator::DynCall { .. } => {
                    self.requires_image.push(user);
                }
                _ => {}
            }
        }
        for local in &body.locals {
            self.drop_type(user, local.ty, drops);
            let target = match hir.types.get(local.ty) {
                Ty::Reference { inner, .. } => *inner,
                _ => local.ty,
            };
            if let Some(element) =
                crate::vector::element(hir, target).or_else(|| crate::channel::element(hir, target))
            {
                self.drop_type(user, element, drops);
            }
        }
    }

    fn drop_type(&mut self, user: Dependency, ty: crate::types::TyId, drops: &drop::Program) {
        if let Some(glue) = drops.value_glue(ty) {
            self.add(user, Dependency::Cleanup(glue));
        }
    }

    fn cleanup(&mut self, id: GlueId, kind: &GlueKind) {
        let user = Dependency::Cleanup(id);
        match kind {
            GlueKind::Supervisor | GlueKind::Observation | GlueKind::ErasedOwned => {
                self.requires_image.push(user);
            }
            GlueKind::Array { element, .. }
            | GlueKind::SymbolicArray { element, .. }
            | GlueKind::Channel { element, .. }
            | GlueKind::Mutex { element }
            | GlueKind::Shared { element }
            | GlueKind::Owned { element }
            | GlueKind::Vector { element }
            | GlueKind::ArrayTail { element, .. } => self.add(user, Dependency::Cleanup(*element)),
            GlueKind::Record(fields) => {
                for field in fields {
                    self.add(user, Dependency::Cleanup(field.glue));
                }
            }
            GlueKind::Enum(variants) => {
                for &field in variants.iter().flat_map(|variant| &variant.fields) {
                    self.add(user, Dependency::Cleanup(field));
                }
            }
            GlueKind::User {
                destructor, fields, ..
            } => {
                self.add(user, Dependency::Cleanup(*fields));
                self.add(user, Dependency::Function(destructor.definition));
            }
            GlueKind::Destructor { destructor, .. } => {
                self.add(user, Dependency::Function(destructor.definition));
            }
            GlueKind::TaskHandle
            | GlueKind::Trivial
            | GlueKind::MutexGuard
            | GlueKind::Condvar
            | GlueKind::Weak
            | GlueKind::Parameter { .. }
            | GlueKind::Manual => {}
        }
    }

    fn transitive_closure(mut self, boundaries: &BTreeSet<hir::DefId>) -> BTreeSet<hir::DefId> {
        let mut blocked = BTreeSet::new();
        let mut functions = BTreeSet::new();
        while let Some(dependency) = self.requires_image.pop() {
            if blocked.insert(dependency) {
                if let Dependency::Function(id) = dependency {
                    functions.insert(id);
                    // Calls reaching a certified concrete ABI can return to
                    // the executable that owns its task and cleanup tables.
                    if boundaries.contains(&id) {
                        continue;
                    }
                }
                self.requires_image
                    .extend(self.dependents.remove(&dependency).into_iter().flatten());
            }
        }
        functions
    }
}
