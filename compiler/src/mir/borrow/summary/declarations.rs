use super::*;

pub(crate) fn path(text: &str) -> Option<(u32, Vec<Step>)> {
    let mut parts = text.split('.');
    let parameter = parts.next()?.parse().ok()?;
    let mut path = Vec::new();
    for part in parts {
        if path.len() >= 128 {
            return None;
        }
        path.push(match part {
            "*" => Step::Deref,
            "[]" => Step::Element,
            _ => Step::Field(part.parse().ok()?),
        });
    }
    Some((parameter, path))
}

pub(crate) fn footprint(text: &str, frame: &Frame) -> Option<Footprint> {
    let (parameter, path) = path(text)?;
    frame
        .inputs
        .iter()
        .enumerate()
        .filter_map(|(index, input)| {
            if input.parameter != parameter {
                return None;
            }
            let suffix = path.strip_prefix(input.path.as_slice())?;
            if suffix.is_empty() && path.is_empty() {
                return Some((
                    input.path.len(),
                    Footprint {
                        input: index as u32,
                        path: Vec::new(),
                    },
                ));
            }
            let [Step::Deref, rest @ ..] = suffix else {
                return None;
            };
            Some((
                input.path.len(),
                Footprint {
                    input: index as u32,
                    path: rest.to_vec(),
                },
            ))
        })
        .max_by_key(|(length, _)| *length)
        .map(|(_, footprint)| footprint)
}

pub(crate) fn declared(
    definition: hir::DefId,
    contract: &crate::modular::Contract,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<FunctionSummary> {
    let signature = hir.types.callable(hir.definitions[definition].ty)?;
    let Ty::Function {
        parameters, result, ..
    } = hir.types.get(signature)
    else {
        return None;
    };
    // A plain raw address is not a reference capability. The memory contract
    // pass handles it, while this domain conservatively retains argument origins.
    if parameters
        .iter()
        .any(|&ty| matches!(hir.types.get(ty), Ty::Pointer { .. }))
    {
        return None;
    }
    from_signature(definition, contract, frame, *result, hir, properties)
}

pub(super) fn from_signature(
    definition: hir::DefId,
    contract: &crate::modular::Contract,
    frame: &Frame,
    result: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<FunctionSummary> {
    // These writes require shared alias identities outside signature-only
    // frames. A read-only reference permission says nothing about the payload.
    if frame.shared_reference_storage
        && contract
            .upper
            .contains(&crate::mir::effects::Effect::MemoryWrite)
    {
        return None;
    }
    let mut summary = FunctionSummary::bottom(definition);
    summary.complete = frame.covers_contract(contract);
    accesses(&mut summary, contract, frame)?;
    let mut normal = Outcome::default();
    returns(&mut normal, contract, frame, result, hir, properties)?;
    normal.writes = writes(&contract.normal, contract, frame, hir, properties)?;
    summary.normal = Some(normal);
    if contract
        .upper
        .contains(&super::super::effects::Effect::Panic)
    {
        summary.panic = Some(Outcome {
            writes: writes(&contract.panic, contract, frame, hir, properties)?,
            ..Outcome::default()
        });
    }
    if contract
        .upper
        .contains(&super::super::effects::Effect::Cancel)
    {
        summary.cancel = Some(Outcome {
            writes: writes(&contract.cancel, contract, frame, hir, properties)?,
            ..Outcome::default()
        });
    }
    Some(summary)
}

fn accesses(
    summary: &mut FunctionSummary,
    contract: &crate::modular::Contract,
    frame: &Frame,
) -> Option<()> {
    for write in [false, true] {
        if write && contract.memory_read_only() {
            continue;
        }
        let paths = if write {
            &contract.writes
        } else {
            &contract.reads
        };
        if let Some(paths) = paths {
            for path in paths {
                let target = footprint(path, frame)?;
                if write {
                    external::writable(target.input, frame)?;
                }
                summary.accesses.insert(Access { target, write });
            }
        } else {
            for (index, _) in frame.inputs.iter().enumerate() {
                if !write || external::writable(index as u32, frame).is_some() {
                    summary.accesses.insert(Access {
                        target: Footprint {
                            input: index as u32,
                            path: Vec::new(),
                        },
                        write,
                    });
                }
            }
        }
    }
    Some(())
}

fn returns(
    outcome: &mut Outcome,
    contract: &crate::modular::Contract,
    frame: &Frame,
    result: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<()> {
    if let Some(paths) = &contract.returns {
        explicit_return_origins(outcome, paths, frame, hir, properties)?;
    } else {
        default_return_origins(outcome, frame, hir, properties)?;
        if matches!(
            hir.types.get(result),
            Ty::Parameter { .. } | Ty::Named { .. }
        ) && !frame.result.is_complete()
        {
            outcome.returned.unknown = true;
        }
    }
    Some(())
}

fn explicit_return_origins(
    outcome: &mut Outcome,
    paths: &[String],
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<()> {
    for source in paths {
        if let Some(origin) = external::origin(source, frame) {
            if frame.result.paths.is_empty() {
                outcome
                    .returned
                    .fields
                    .entry(Vec::new())
                    .or_default()
                    .insert(origin);
            }
            for requirement in &frame.result.paths {
                add_reference_return(outcome, origin, requirement, frame, hir, properties)?;
            }
        } else {
            let (parameter, path) = path(source)?;
            outcome
                .returned
                .parameters
                .entry(Vec::new())
                .or_default()
                .insert(ParameterOrigin { parameter, path });
        }
    }
    Some(())
}

fn default_return_origins(
    outcome: &mut Outcome,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<()> {
    for requirement in &frame.result.paths {
        if requirement.path.contains(&Step::Deref) {
            continue;
        }
        for (index, _) in frame.inputs.iter().enumerate() {
            if frame.outlives(index as u32, requirement.region) {
                add_reference_return(
                    outcome,
                    Origin::Input(index as u32),
                    requirement,
                    frame,
                    hir,
                    properties,
                )?;
            }
        }
        // Covariance alone never grants an exclusive capability. A mutable
        // result must descend from an actual writable input, not a static read.
        if requirement.kind == RequirementKind::Reference
            && !requirement.invariant
            && !requirement.mutable
        {
            outcome
                .returned
                .fields
                .entry(requirement.path.clone())
                .or_default()
                .insert(Origin::Static);
        }
    }
    Some(())
}

fn add_reference_return(
    outcome: &mut Outcome,
    origin: Origin,
    requirement: &Requirement,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<()> {
    if requirement.kind == RequirementKind::TaskScope {
        return add_task_return(outcome, origin, requirement, frame, hir);
    }
    if origin == Origin::Static {
        if requirement.mutable || requirement.invariant {
            return None;
        }
        outcome
            .returned
            .fields
            .entry(requirement.path.clone())
            .or_default()
            .insert(origin);
        return Some(());
    }
    let Origin::Input(input) = origin else {
        return None;
    };
    if requirement.mutable && external::writable(input, frame).is_none() {
        return Some(());
    }
    let Ty::Reference { inner, .. } = hir.types.get(frame.inputs[input as usize].ty) else {
        return Some(());
    };
    let mut paths = return_targets(*inner, requirement.pointee, hir, properties)?.paths;
    let opaque_view = paths.is_empty() && byte_view(*inner, requirement.pointee, hir, properties);
    if opaque_view {
        // A byte view can describe owned storage (String -> str), not a source
        // field. Retain the owner as a may-alias footprint. This is never a
        // general reinterpretation rule for signature-only callbacks.
        paths.push(Vec::new());
    }
    for path in paths {
        let returned = if opaque_view || frame.inputs[input as usize].mutable || !path.is_empty() {
            fresh_return(
                outcome,
                origin,
                Footprint { input, path },
                requirement.mutable,
            )?
        } else {
            origin
        };
        outcome
            .returned
            .fields
            .entry(requirement.path.clone())
            .or_default()
            .insert(returned);
    }
    Some(())
}

fn fresh_return(
    outcome: &mut Outcome,
    parent: Origin,
    target: Footprint,
    mutable: bool,
) -> Option<Origin> {
    let id = outcome.loans.len() as u32;
    if id >= 128 {
        return None;
    }
    outcome.loans.push(FreshLoan {
        targets: vec![target],
        parents: BTreeSet::from([parent]),
        mutable,
        unknown: false,
    });
    Some(Origin::Fresh(id))
}

fn byte_view(root: TyId, target: TyId, hir: &hir::Program, properties: &Structural) -> bool {
    if target != TyId::STR
        && !matches!(hir.types.get(target), Ty::Slice(inner) if byte(*inner, hir))
    {
        return false;
    }
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if seen.len() > 4096 {
            return false;
        }
        let element = crate::vector::sequence_element(hir, ty);
        if ty == TyId::STR || element.is_some_and(|ty| byte(ty, hir)) {
            return true;
        }
        if !matches!(hir.types.get(ty), Ty::Reference { .. } | Ty::Pointer { .. })
            && let Some(fields) = children(ty, hir, properties)
        {
            pending.extend(fields.into_iter().map(|(_, ty)| ty));
        }
    }
    false
}

fn byte(ty: TyId, hir: &hir::Program) -> bool {
    matches!(
        hir.types.get(ty),
        Ty::Integer {
            signed: false,
            bits: 8
        }
    )
}

fn add_task_return(
    outcome: &mut Outcome,
    origin: Origin,
    requirement: &Requirement,
    frame: &Frame,
    hir: &hir::Program,
) -> Option<()> {
    let Origin::Input(input) = origin else {
        return None;
    };
    let source = &frame.inputs[input as usize];
    let Some((_, source_result)) = crate::tasks::task_arguments(hir, source.ty) else {
        return Some(());
    };
    let (_, result) = crate::tasks::task_arguments(hir, requirement.pointee)?;
    if !hir.types.compatible(source_result, result) || !frame.outlives(input, requirement.region) {
        return Some(());
    }
    outcome
        .returned
        .parameters
        .entry(requirement.path.clone())
        .or_default()
        .insert(ParameterOrigin {
            parameter: source.parameter,
            path: source.path.clone(),
        });
    outcome
        .returned
        .fields
        .entry(requirement.path.clone())
        .or_default()
        .insert(origin);
    Some(())
}

/// A mismatched pointee is irrelevant only when its storage projections are
/// understood. Opaque referents and unsupported view conversions are unknown.
pub(super) fn disjoint_return_source(
    input: &Input,
    requirement: &Requirement,
    hir: &hir::Program,
    properties: &Structural,
) -> bool {
    if requirement.kind != RequirementKind::Reference
        || matches!(
            hir.types.get(requirement.pointee),
            Ty::Dynamic { .. } | Ty::Parameter { .. } | Ty::Str | Ty::Slice(_)
        )
    {
        return false;
    }
    let Ty::Reference { inner, .. } = hir.types.get(input.ty) else {
        return false;
    };
    return_targets(*inner, requirement.pointee, hir, properties)
        .is_some_and(|targets| targets.complete && targets.paths.is_empty())
}

struct ReturnTargets {
    paths: Vec<Vec<Step>>,
    complete: bool,
}

fn return_targets(
    root: TyId,
    target: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<ReturnTargets> {
    let mut pending = vec![(root, Vec::new())];
    let mut result = ReturnTargets {
        paths: Vec::new(),
        complete: true,
    };
    let mut budget = 4096usize;
    while let Some((ty, path)) = pending.pop() {
        budget = budget.checked_sub(1)?;
        if path.len() > 64 || result.paths.len() >= 128 {
            return None;
        }
        if hir.types.compatible(ty, target) {
            result.paths.push(path);
        } else if let Some(fields) = children(ty, hir, properties) {
            for (suffix, ty) in fields {
                let mut projected = path.clone();
                projected.extend(suffix);
                pending.push((ty, projected));
            }
        } else {
            // A nested reference already has its own input in the frame.
            result.complete &= matches!(
                hir.types.get(ty),
                Ty::Void
                    | Ty::Bool
                    | Ty::Char
                    | Ty::Integer { .. }
                    | Ty::Float { .. }
                    | Ty::Reference { .. }
                    | Ty::Function { .. }
                    | Ty::ForAll { .. }
            );
        }
    }
    Some(result)
}

fn writes(
    stores: &[crate::external::ReferenceStore],
    contract: &crate::modular::Contract,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<Vec<Write>> {
    if contract.memory_read_only() {
        return Some(Vec::new());
    }
    let mut result = Vec::new();
    let specified: BTreeSet<_> = stores
        .iter()
        .filter_map(|store| footprint(&store.target, frame))
        .collect();
    for store in stores {
        result.push(declared_write(store, frame)?);
    }
    for (index, input) in frame.inputs.iter().enumerate() {
        let Storage::Pointee {
            input: parent,
            path,
        } = &input.storage
        else {
            continue;
        };
        if external::writable(*parent, frame).is_none() {
            continue;
        }
        let target = Footprint {
            input: *parent,
            path: path.clone(),
        };
        if specified.contains(&target) {
            continue;
        }
        let allowed = contract.writes.as_ref().is_none_or(|paths| {
            paths
                .iter()
                .filter_map(|path| footprint(path, frame))
                .any(|frame| frame.input == target.input && target.path.starts_with(&frame.path))
        });
        if !allowed {
            continue;
        }
        result.push(Write {
            target,
            value: reference_store_sources(index, input, frame, hir, properties),
            definite: false,
        });
    }
    havoc_pointees(&mut result, contract, frame, hir, properties);
    Some(result)
}

fn reference_store_sources(
    index: usize,
    input: &Input,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) -> Value {
    let mut origins: BTreeSet<_> = (0..frame.inputs.len())
        .map(|source| source as u32)
        .filter(|&source| frame.outlives(source, input.region))
        .map(Origin::Input)
        .collect();
    origins.insert(Origin::Input(index as u32));
    if shared_plain_view(input.ty, hir, properties) {
        // An origin-free shared view is also valid when backed by static data.
        origins.insert(Origin::Static);
    }
    Value {
        fields: BTreeMap::from([(Vec::new(), origins)]),
        ..Value::default()
    }
}

fn havoc_pointees(
    result: &mut Vec<Write>,
    contract: &crate::modular::Contract,
    frame: &Frame,
    hir: &hir::Program,
    properties: &Structural,
) {
    for (index, input) in frame.inputs.iter().enumerate() {
        if external::writable(index as u32, frame).is_none() {
            continue;
        }
        let Ty::Reference { inner, .. } = hir.types.get(input.ty) else {
            continue;
        };
        let target = Footprint {
            input: index as u32,
            path: Vec::new(),
        };
        if result.iter().any(|write| write.target == target) {
            continue;
        }
        if let Some(fields) = typed_record_fields(*inner, hir, properties) {
            // Reference slots already have typed writes. An aggregate havoc
            // would reintroduce unrelated argument origins into those slots.
            for (path, ty) in fields {
                let target = Footprint {
                    input: target.input,
                    path,
                };
                havoc_field(result, contract, frame, target, ty, hir);
            }
        } else {
            havoc_field(result, contract, frame, target, *inner, hir);
        }
    }
}

fn typed_record_fields(
    ty: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> Option<Vec<(Vec<Step>, TyId)>> {
    let mut pending = vec![(Vec::new(), ty)];
    let mut fields = Vec::new();
    let mut remaining = ORIGIN_LIMIT;
    while let Some((path, ty)) = pending.pop() {
        remaining = remaining.checked_sub(1)?;
        if !path.is_empty() && (scalar_storage(ty, hir) || shared_plain_view(ty, hir, properties)) {
            fields.push((path, ty));
            continue;
        }
        let members = properties.fields(ty)?;
        let Ty::Named { definition, .. } = hir.types.get(ty) else {
            return None;
        };
        let record = hir
            .records
            .iter()
            .find(|record| record.definition == *definition)?;
        if properties.union(ty)
            || record.fields.len() != members.len()
            || members.is_empty()
            || members.len() > remaining
        {
            return None;
        }
        for (index, &member) in members.iter().enumerate() {
            let mut path = path.clone();
            path.push(Step::Field(index as u32));
            pending.push((path, member));
        }
    }
    Some(fields)
}

fn shared_plain_view(ty: TyId, hir: &hir::Program, properties: &Structural) -> bool {
    let Ty::Reference {
        inner,
        mutable: false,
        ..
    } = hir.types.get(ty)
    else {
        return false;
    };
    matches!(hir.types.get(*inner), Ty::Str) || !properties.carries_origins(*inner)
}

fn scalar_storage(mut ty: TyId, hir: &hir::Program) -> bool {
    for _ in 0..64 {
        match hir.types.get(ty) {
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
                ty = *inner;
            }
            kind => {
                return matches!(
                    kind,
                    Ty::Integer { .. } | Ty::Float { .. } | Ty::Bool | Ty::Char
                );
            }
        }
    }
    false
}

fn havoc_field(
    writes: &mut Vec<Write>,
    contract: &crate::modular::Contract,
    frame: &Frame,
    target: Footprint,
    ty: TyId,
    hir: &hir::Program,
) {
    if writes.iter().any(|write| write.target == target)
        || contract.writes.as_ref().is_some_and(|paths| {
            !paths.iter().any(|path| {
                footprint(path, frame).is_some_and(|allowed| {
                    allowed.input == target.input && target.path.starts_with(&allowed.path)
                })
            })
        })
    {
        return;
    }
    writes.push(Write {
        target,
        value: Value {
            unknown: !scalar_storage(ty, hir),
            ..Value::default()
        },
        definite: false,
    });
}

fn declared_write(store: &crate::external::ReferenceStore, frame: &Frame) -> Option<Write> {
    if let Some(write) = external::write(store, frame) {
        return Some(write);
    }
    let target = footprint(&store.target, frame)?;
    external::writable(target.input, frame)?;
    let mut value = Value::default();
    for source in &store.sources {
        let (parameter, path) = path(source)?;
        value
            .parameters
            .entry(Vec::new())
            .or_default()
            .insert(ParameterOrigin { parameter, path });
    }
    Some(Write {
        target,
        value,
        definite: store.definite,
    })
}
