use super::super::{
    BuildResult, bindings, emission_error, entry::Catalog, link_symbol, source_error, stdlib,
};
use super::{
    Build, PackageSession, Plan, Slot, Unit, generics, standard_dependencies::Dependency, timing,
};
use crate::{Compilation, hir, modular::capsule::NativeView, mono, source::FileId};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};

pub(super) struct Prepared {
    compilation: Compilation,
    own: Vec<FileId>,
    hir: hir::Program,
    bodies: BTreeMap<usize, hir::DefId>,
    callees: BTreeMap<hir::DefId, crate::external::Digest>,
    image: BTreeSet<hir::DefId>,
    scalar: BTreeSet<hir::DefId>,
    source_check_clean: bool,
}

impl Prepared {
    pub fn new(
        inputs: (Compilation, Vec<FileId>),
        plan: &Plan,
        native: Option<&[(usize, &NativeView)]>,
        helpers: &BTreeSet<u16>,
        dirty: &BTreeSet<usize>,
        catalog: Option<&Catalog>,
    ) -> Result<Self, String> {
        let (mut compilation, own) = inputs;
        plan.bodies
            .bind_providers(&mut compilation, helpers, dirty, plan.shape);
        let entry_dirty = dirty.iter().any(|&i| plan.bodies.entries[i].name == "main");
        if entry_dirty && catalog.is_some() {
            compilation.load_imported_std();
        }
        let spans = catalog
            .filter(|_| entry_dirty)
            .map(|c| c.spans(&compilation))
            .unwrap_or_default();
        let boundaries = spans.keys().copied().filter(|_| dirty.len() == 1).collect();
        let (mut hir, source_check_clean) = compilation
            .check_native_function_templates(&boundaries)
            .ok_or_else(|| {
                compilation
                    .diagnostics
                    .first()
                    .map(|d| d.render(&compilation.sources))
                    .unwrap_or("function input check failed".into())
            })?;
        if native.is_none() && !source_check_clean {
            return Err("function input needs whole-source coverage diagnostics".into());
        }
        if !compilation.warnings.is_empty()
            || compilation
                .mir_analysis
                .as_ref()
                .expect("checked template MIR")
                .contracts
                .dependencies
                .values()
                .any(|s| !s.is_empty())
        {
            return Err("function input needs whole-source diagnostics or trust".into());
        }
        let mut scalar = BTreeSet::new();
        if let Some(deps) = native {
            scalar = generics::linkable(&hir, &compilation.symbols, deps.iter().map(|(_, v)| *v));
            scalar.extend(plan.links(&hir, &compilation)?);
        }
        let mut bodies = BTreeMap::new();
        let mut image = BTreeSet::new();
        let mut callees = BTreeMap::new();
        for (i, d) in hir
            .definitions
            .iter()
            .enumerate()
            .filter(|(_, d)| d.kind == hir::DefinitionKind::Function)
        {
            let id = hir::DefId(i as u32);
            if let Some(&key) = spans.get(&d.span) {
                callees.insert(id, key);
            }
            if let Some(index) = compilation
                .sources
                .file(d.span.file)
                .path
                .to_str()
                .and_then(|p| plan.bodies.at(p, d.span.start))
            {
                bodies.insert(index, id);
            } else if crate::stdlib::reachability::image_entry(&compilation, d.span) {
                image.insert(id);
            }
        }
        // A process entry has no Cavo caller or incoming reference. Check its
        // concrete body against the same conservative contract as the bootstrap
        // declaration, including the ordinary declared-summary comparison.
        for (&index, &id) in &bodies {
            if plan.bodies.entries[index].name == "main" {
                hir.modular.functions.entry(id).or_insert_with(|| {
                    crate::modular::Contract::conservative(hir.definitions[id].span)
                });
            }
        }
        if bodies.len() != plan.bodies.entries.len() {
            return Err("native body declaration is missing".into());
        }
        Ok(Self {
            compilation,
            own,
            hir,
            bodies,
            callees,
            image,
            scalar,
            source_check_clean,
        })
    }

    fn support(&self, index: usize) -> BTreeSet<hir::DefId> {
        let id = self.bodies[&index];
        let mut support = self.image.clone();
        support.extend(
            self.bodies
                .values()
                .copied()
                .filter(|&candidate| candidate != id),
        );
        support
    }

    pub fn check(&self, index: usize, label: &str) -> Result<(), String> {
        // Expand implicit dispatch and cleanup in the checked program. Only
        // sibling handlers may use the contracts already checked in support.
        let siblings = self
            .bodies
            .iter()
            .filter_map(|(&i, &id)| (i != index).then_some(id))
            .collect();
        check_definitions(
            &self.compilation,
            &self.hir,
            &[self.bodies[&index]],
            label,
            &siblings,
        )
    }

    pub fn emit(
        &self,
        build: &Build<'_>,
        session: &PackageSession<'_>,
        plan: &Plan,
        index: usize,
        slot: &Slot<'_>,
        input: super::PackageInput<'_>,
    ) -> BuildResult<(Unit, Vec<Dependency>)> {
        let label = &plan.bodies.entries[index].name;
        let c = &self.compilation;
        let support = self.support(index);
        let mut linked = self.scalar.clone();
        linked.extend(&support);
        let started = Instant::now();
        let catalog = input.entry_callees.filter(|_| label == "main");
        let callee = |hir: &hir::Program, key: &mono::InstanceKey| {
            catalog?.resolve(*self.callees.get(&key.definition)?, hir, key, &c.symbols)
        };
        let provided = |hir: &hir::Program, key: &mono::InstanceKey| {
            callee(hir, key).map(|export| export.kind)
        };
        let mut program = specialize(
            c,
            &self.hir,
            &[self.bodies[&index]],
            label,
            &linked,
            Some(&provided),
        )?;
        // Only native units must transfer image-owned dispatch and cleanup tables.
        let root = program.instances[program.roots[0].0 as usize].definition;
        let import_reclaim = input.shared_reclaim && label == "main";
        let image = if import_reclaim {
            crate::stdlib::exports::image_functions_with_reclaim(&program)
        } else {
            crate::stdlib::exports::image_functions(
                &program.hir,
                &program.mir,
                &program.analysis.drops,
            )
        };
        if image.contains(&root) {
            return Err(format!("{label} needs its owning native image").into());
        }
        timing("mono", label, started.elapsed());
        let dependencies = slot.standard.map_or_else(Vec::new, |standard| {
            standard.used_by(c, &self.hir, self.bodies[&index], &program)
        });
        let mut bindings = bindings(c, &program, &self.own, false, &linked)?;
        // All task-local destructors and dispatch targets belong to the image.
        bindings.shared_task_context = input.database.is_some();
        bindings.import_reclaim = import_reclaim;
        for instance in &program.instances {
            if let Some(export) = callee(&program.hir, &instance.key) {
                bindings
                    .imports
                    .insert(instance.definition, export.symbol());
            } else if support.contains(&instance.key.definition) {
                bindings.imports.insert(
                    instance.definition,
                    link_symbol(&self.hir, &c.symbols, instance.key.definition)?,
                );
            }
        }
        let instances = generics::requests(&program, &c.symbols, &self.scalar, &mut bindings)?;
        let started = Instant::now();
        let artifact = build
            .compiler
            .emit_package_unit(&mut program, &c.symbols, false, &bindings)
            .map_err(|e| emission_error(c, e))?;
        timing("ir", label, started.elapsed());
        let standard = stdlib::required(c, &program.hir, &bindings, &artifact.llvm_ir);
        let object = session.compile(&slot.name, &artifact)?;
        if crate::driver::incremental::trace() {
            eprintln!(
                "cavo cache: root function {label} built ({} concrete bodies)",
                program.mir.functions.len()
            );
            if label == "main" {
                let names: Vec<_> = program
                    .mir
                    .functions
                    .iter()
                    .map(|b| c.symbols.get(program.hir.definitions[b.definition].name))
                    .collect();
                eprintln!("cavo cache: entry concrete functions {}", names.join(", "));
            }
        }
        Ok((
            Unit {
                object,
                instances,
                standard,
                source_check_clean: self.source_check_clean,
            },
            dependencies,
        ))
    }
}

fn specialize(
    c: &Compilation,
    hir: &hir::Program,
    roots: &[hir::DefId],
    label: &str,
    linked: &BTreeSet<hir::DefId>,
    provider: Option<&mono::InstanceProvider<'_>>,
) -> Result<crate::codegen::PackageProgram, String> {
    let program = crate::codegen::PackageProgram::specialize(
        hir,
        &root_keys(roots),
        mono::Context {
            symbols: &c.symbols,
            sources: &c.sources,
            external: &[],
        },
        linked,
        provider,
        None,
    )
    .map_err(|e| source_error(c, e.span, &e))?;
    check_ownership(&program.analysis, roots, label)?;
    Ok(program)
}

fn root_keys(roots: &[hir::DefId]) -> Vec<mono::InstanceKey> {
    roots
        .iter()
        .map(|&definition| mono::InstanceKey {
            definition,
            arguments: Vec::new(),
        })
        .collect()
}

fn check_ownership(
    analysis: &crate::mir::Analysis,
    roots: &[hir::DefId],
    label: &str,
) -> Result<(), String> {
    // These roots have no type or const parameters and retain their original DefId.
    let complete: BTreeSet<_> = analysis
        .borrows
        .summaries
        .iter()
        .filter(|s| s.complete && !s.limited && s.assumptions.is_empty())
        .map(|s| s.definition)
        .collect();
    if roots
        .iter()
        .any(|id| !analysis.borrows.declared_complete.contains(id) || !complete.contains(id))
        || analysis
            .contracts
            .dependencies
            .values()
            .any(|v| !v.is_empty())
    {
        return Err(format!("{label} needs whole-image ownership analysis"));
    }
    Ok(())
}

pub(in crate::driver::incremental) fn check_definitions(
    c: &Compilation,
    hir: &hir::Program,
    roots: &[hir::DefId],
    label: &str,
    linked: &BTreeSet<hir::DefId>,
) -> Result<(), String> {
    let context = mono::Context {
        symbols: &c.symbols,
        sources: &c.sources,
        external: &[],
    };
    let mut concrete = mono::prepare_concrete(
        hir,
        &root_keys(roots),
        &context,
        mono::Options::default(),
        linked,
        None,
    )
    .map_err(|e| source_error(c, e.span, &e))?;
    let mut analysis = concrete
        .check_frames(&context)
        .map_err(|e| source_error(c, e.span, &e))?;
    check_ownership(analysis.analysis(), roots, label)?;
    if !analysis.coverage_warnings(&c.stdlib_files).is_empty() {
        return Err(format!("{label} needs whole-source coverage diagnostics"));
    }
    let frames = analysis.independent_frames(&c.symbols)?;
    if !frames.assumptions.is_empty() || roots.iter().any(|id| !frames.established.contains(id)) {
        return Err(format!("{label} needs its caller's task frame"));
    }
    Ok(())
}
