//! Proof checking, specialization, and LLVM emission for one package.
use super::super::{
    BuildError, BuildResult,
    cache::{PackageObjects, PackageUnit},
    emission_error, root, source_error,
    symbols::{bindings, link_symbol, roots},
};
use super::{Build, Bundled, PackageInput, entry, stdlib, trace_package};
use crate::{
    Compilation,
    codegen::{Artifact, PackageProgram, UnitBindings, partitions},
    driver::incremental::{generics, timing},
    hir::{self, properties::Structural},
    modular::capsule::{CheckedInterface, InterfaceCheck, NativeView, PackageProof},
    mono::{self, native::Request},
    native::{Compiler, PackageObject, PackageSession},
    packages::Package,
    source::FileId,
    types::Ty,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};

struct CheckedSource {
    compilation: Compilation,
    files: Vec<FileId>,
    hir: hir::Program,
    proof: PackageProof,
    view: NativeView,
    executable: bool,
}

struct BodySelection {
    roots: Vec<mono::InstanceKey>,
    linkable: BTreeSet<hir::DefId>,
    helpers: BTreeMap<hir::DefId, u16>,
    imported_entry: Option<hir::DefId>,
}

pub(super) struct CheckedUnit {
    source_check_clean: bool,
    standard_imports: u8,
    shared_reclaim: bool,
    entry_callees: entry::Catalog,
    helpers: BTreeSet<u16>,
    view: NativeView,
    artifact: Artifact,
    partitions: Option<Vec<partitions::Unit>>,
    instances: BTreeSet<Request>,
}

impl Build<'_> {
    pub(super) fn compile_package(
        &self,
        index: usize,
        dependencies: &[(usize, &NativeView)],
        bundled: &Bundled<'_>,
        input: PackageInput<'_>,
    ) -> Result<CheckedUnit, String> {
        let package = &self.graph.packages[index];
        let name = &package.manifest.name;
        trace_package(name, "started");
        let executable = index == self.graph.root;
        let (compilation, files, (view, hir, proof)) = bundled.check(
            name,
            || self.inputs(index, dependencies, input),
            |compilation, files| checked_view(compilation, files, input, executable),
        )?;
        trace_package(name, "checked");
        let mut source = CheckedSource {
            compilation,
            files,
            hir,
            proof,
            view,
            executable,
        };
        let selection = source.select_bodies(dependencies, input.plan)?;
        let program = source.specialize(&selection, name)?;
        source.emit(self.compiler, package, input, &selection, program)
    }
}

impl CheckedSource {
    fn select_bodies(
        &self,
        dependencies: &[(usize, &NativeView)],
        plan: Option<&root::Plan>,
    ) -> Result<BodySelection, String> {
        let mut roots = roots(&self.hir, &self.compilation, &self.files, self.executable)?;
        roots.retain(|root| !self.proof.image.contains(&root.definition));
        let mut linkable = generics::linkable(
            &self.hir,
            &self.compilation.symbols,
            dependencies
                .iter()
                .map(|&(_, view)| view)
                .chain(std::iter::once(&self.view)),
        );
        if let Some(plan) = plan {
            linkable.extend(plan.links(&self.hir, &self.compilation)?);
        }
        let helpers = plan
            .filter(|plan| plan.has_bodies())
            .map(|plan| self.add_helper_roots(plan, &mut roots))
            .unwrap_or_default();
        let imported_entry = plan.and_then(|plan| plan.entry_import(&self.compilation, &self.hir));
        Ok(BodySelection {
            roots,
            linkable,
            helpers,
            imported_entry,
        })
    }

    fn add_helper_roots(
        &self,
        plan: &root::Plan,
        roots: &mut Vec<mono::InstanceKey>,
    ) -> BTreeMap<hir::DefId, u16> {
        let mut helpers = BTreeMap::new();
        for instance in mono::default_roots(&self.hir) {
            let span = self.hir.definitions[instance.definition].span;
            if let Some(slot) = self
                .compilation
                .sources
                .file(span.file)
                .path
                .to_str()
                .and_then(|path| plan.bodies.helper(path, span.start))
                && plan.bodies.preferred.contains(&slot)
                && instance.arguments.is_empty()
            {
                helpers.insert(instance.definition, slot);
                roots.push(instance);
            }
        }
        helpers
    }

    fn specialize(
        &mut self,
        selection: &BodySelection,
        name: &str,
    ) -> Result<PackageProgram, String> {
        let started = Instant::now();
        let liveness = self.proof.liveness.take();
        let program = PackageProgram::specialize(
            &self.hir,
            &selection.roots,
            mono::Context {
                symbols: &self.compilation.symbols,
                sources: &self.compilation.sources,
                external: &[],
            },
            &selection.linkable,
            None,
            liveness.as_ref(),
        )
        .map_err(|error| source_error(&self.compilation, error.span, &error))?;
        timing("mono", name, started.elapsed());
        Ok(program)
    }

    fn emit(
        mut self,
        compiler: &Compiler,
        package: &Package,
        input: PackageInput<'_>,
        selection: &BodySelection,
        mut program: PackageProgram,
    ) -> Result<CheckedUnit, String> {
        let (mut bindings, helpers) = self.bind(&program, selection, input.database.is_some())?;
        let mut instances = generics::requests(
            &program,
            &self.compilation.symbols,
            &selection.linkable,
            &mut bindings,
        )?;
        let entry = selection.imported_entry;
        let entry_callees = entry
            .map(|id| entry::exports(&self.compilation, &mut program, id, input, &mut bindings))
            .unwrap_or_default();
        let started = Instant::now();
        let artifact = compiler
            .emit_package_unit(
                &mut program,
                &self.compilation.symbols,
                self.executable,
                &bindings,
            )
            .map_err(|error| emission_error(&self.compilation, error))?;
        // The initial entry is inspected for reusable callees. Its own object
        // supplies its generic requests, so retain only imports used here.
        if entry.is_some() {
            instances
                .retain(|request| artifact.llvm_ir.contains(&format!("@{}", request.symbol())));
        }
        timing("ir", &package.manifest.name, started.elapsed());
        let partitions = self.partition(compiler, package, &artifact, &program, &bindings);
        let standard_imports = stdlib::required(
            &self.compilation,
            &program.hir,
            &bindings,
            &artifact.llvm_ir,
        );
        if !self.executable && input.core.is_some() {
            self.refine_interface(&mut program)?;
        }
        Ok(CheckedUnit {
            source_check_clean: self.proof.source_check_clean,
            entry_callees,
            shared_reclaim: entry.is_some() && crate::supervised::has_cleanup(&program),
            helpers,
            standard_imports,
            view: self.view,
            artifact,
            partitions,
            instances,
        })
    }

    fn bind(
        &self,
        program: &mono::Program,
        selection: &BodySelection,
        shared_task_context: bool,
    ) -> Result<(UnitBindings, BTreeSet<u16>), String> {
        let mut bindings = bindings(
            &self.compilation,
            program,
            &self.files,
            self.executable,
            &selection.linkable,
        )?;
        bindings.imported_entry = selection.imported_entry;
        if let Some(id) = selection.imported_entry {
            bindings
                .imports
                .insert(id, link_symbol(&self.hir, &self.compilation.symbols, id)?);
        }
        let helpers = self.export_helpers(program, &selection.helpers, &mut bindings)?;
        bindings.shared_task_context = shared_task_context;
        Ok((bindings, helpers))
    }

    fn export_helpers(
        &self,
        program: &mono::Program,
        providers: &BTreeMap<hir::DefId, u16>,
        bindings: &mut UnitBindings,
    ) -> Result<BTreeSet<u16>, String> {
        let borrows = &program.analysis.borrows;
        let complete: BTreeSet<_> = borrows
            .summaries
            .iter()
            .filter(|summary| {
                summary.complete && !summary.limited && summary.assumptions.is_empty()
            })
            .map(|summary| summary.definition)
            .collect();
        let mut helpers = BTreeSet::new();
        for instance in &program.instances {
            if let Some(&slot) = providers.get(&instance.key.definition)
                && complete.contains(&instance.definition)
                && borrows.declared_complete.contains(&instance.definition)
            {
                bindings.exports.insert(
                    instance.definition,
                    link_symbol(
                        &self.hir,
                        &self.compilation.symbols,
                        instance.key.definition,
                    )?,
                );
                helpers.insert(slot);
            }
        }
        Ok(helpers)
    }

    fn partition(
        &self,
        compiler: &Compiler,
        package: &Package,
        artifact: &Artifact,
        program: &mono::Program,
        bindings: &UnitBindings,
    ) -> Option<Vec<partitions::Unit>> {
        let started = Instant::now();
        let role = if self.executable {
            partitions::package::Role::Executable
        } else {
            partitions::package::Role::Library {
                sources: &self.compilation.sources,
                exports: &bindings.exports,
            }
        };
        let partitions = compiler.partition_package(
            artifact,
            program,
            &self.compilation.symbols,
            &package.namespace,
            role,
        );
        timing("partitions", &package.manifest.name, started.elapsed());
        partitions
    }

    fn refine_interface(&mut self, program: &mut PackageProgram) -> Result<(), String> {
        // A template using generic containers can need a concrete ownership proof.
        let mut concrete = crate::stdlib::exports::concrete_proofs(program);
        let template = &self
            .compilation
            .mir_analysis
            .as_ref()
            .expect("checked package")
            .borrows;
        for summary in &template.summaries {
            if summary.complete
                && !summary.limited
                && template.declared_complete.contains(&summary.definition)
            {
                concrete.remove(&summary.definition);
            }
        }
        let shape = program.structural_properties();
        concrete.retain(|&id| {
            !self.proof.image.contains(&id) && closed_signature(&self.hir, &shape, id)
        });
        crate::stdlib::exports::keep_address_targets(&self.hir, &mut concrete);
        if !concrete.is_empty() {
            let interface =
                self.proof
                    .interface(&self.compilation, &self.files, &self.hir, &concrete)?;
            self.view = NativeView::new(interface)?;
        }
        Ok(())
    }
}

// Keep the concrete proof local when there is no returned reference and at
// most one exclusive destination. Shared inputs and by-value arguments must
// have storage without origins, so they cannot receive an outward store.
fn closed_signature(hir: &hir::Program, shape: &Structural, id: hir::DefId) -> bool {
    let definition = &hir.definitions[id];
    if !definition.generic_parameter_kinds.is_empty() {
        return false;
    }
    let Some(signature) = hir.types.callable(definition.ty) else {
        return false;
    };
    let Ty::Function {
        parameters, result, ..
    } = hir.types.get(signature)
    else {
        return false;
    };
    if shape.get(*result).references {
        return false;
    }
    let mut has_exclusive = false;
    parameters.iter().all(|&ty| match hir.types.get(ty) {
        Ty::Reference {
            mutable: true,
            inner,
            ..
        } => !std::mem::replace(&mut has_exclusive, true) && !shape.get(*inner).references,
        Ty::Reference { inner, .. } => !shape.carries_origins(*inner),
        _ => !shape.carries_origins(ty),
    })
}

impl CheckedUnit {
    pub(super) fn into_objects(
        self,
        session: &PackageSession<'_>,
        namespace: &str,
    ) -> BuildResult<PackageUnit> {
        let (core, bodies) = self.object_files(session, namespace)?;
        Ok(PackageUnit {
            view: self.view,
            instances: self.instances,
            source_check_clean: self.source_check_clean,
            objects: PackageObjects {
                standard_imports: self.standard_imports,
                shared_reclaim: self.shared_reclaim,
                entry_callees: self.entry_callees,
                helpers: self.helpers,
                core,
                bodies,
            },
        })
    }

    fn object_files(
        &self,
        session: &PackageSession<'_>,
        namespace: &str,
    ) -> BuildResult<(PackageObject, Vec<(u8, PackageObject)>)> {
        if let Some(partitions) = &self.partitions {
            match partition_objects(session, namespace, partitions, self.artifact.io) {
                Ok(objects) => return Ok(objects),
                Err(BuildError::Retry(problem)) => {
                    trace_package(namespace, &format!("partition retry ({problem})"))
                }
                Err(error) => return Err(error),
            }
        }
        let core = session.compile(namespace, &self.artifact)?;
        Ok((core, Vec::new()))
    }
}

fn partition_objects(
    session: &PackageSession<'_>,
    namespace: &str,
    partitions: &[partitions::Unit],
    io: bool,
) -> BuildResult<(PackageObject, Vec<(u8, PackageObject)>)> {
    let compiled = session.compile_partitions(partitions, io)?;
    let mut core = None;
    let mut bodies = Vec::new();
    for (unit, object) in partitions.iter().zip(compiled) {
        if unit.name == namespace {
            core = Some(object);
            continue;
        }
        let slot = (0..partitions::package::SLOTS as u8)
            .find(|&slot| unit.name == partitions::package::name(namespace, slot.into()))
            .ok_or("invalid package body object identifier")?;
        bodies.push((slot, object));
    }
    Ok((core.ok_or("base package object was not emitted")?, bodies))
}

fn checked_view(
    compilation: &mut Compilation,
    own: &[FileId],
    root: PackageInput<'_>,
    executable: bool,
) -> Result<(NativeView, hir::Program, PackageProof), String> {
    let (interface, hir, image) = CheckedInterface::check_program(
        compilation,
        own,
        InterfaceCheck::Native {
            keep_image_bodies: !executable && (root.database.is_some() || root.app.is_some()),
        },
    )
    .map_err(|problem| {
        if (root.plan.is_some() || root.bundled().next().is_some())
            && let Some(diag) = compilation.diagnostics.first()
        {
            diag.render(&compilation.sources)
        } else {
            problem
        }
    })?;
    Ok((NativeView::new(interface)?, hir, image))
}
