use super::*;
use crate::types::{ConstKind, ConstValue};

pub(super) struct Glues<'a> {
    pub(super) hir: &'a mut hir::Program,
    pub(super) properties: &'a Structural,
    pub(super) entries: Vec<Glue>,
    pub(super) indices: HashMap<TyId, GlueId>,
    destructors: HashMap<TyId, GlueId>,
    tails: HashMap<TyId, GlueId>,
}
impl<'a> Glues<'a> {
    pub(super) fn new(hir: &'a mut hir::Program, properties: &'a Structural) -> Self {
        Self {
            hir,
            properties,
            entries: Vec::new(),
            indices: HashMap::new(),
            destructors: HashMap::new(),
            tails: HashMap::new(),
        }
    }

    pub(super) fn resolve(&mut self, ty: TyId, depth: usize) -> Result<GlueId, Error> {
        if let Some(&id) = self.indices.get(&ty) {
            return Ok(id);
        }
        self.check_limit(depth)?;
        let structural = self.structure(ty, depth + 1)?;
        let Some(destructor) = self.destructor_selection(ty)? else {
            return Ok(structural);
        };
        self.insert(
            ty,
            GlueKind::User {
                concrete: concrete_arguments(self.hir, &destructor.type_arguments),
                destructor,
                fields: structural,
            },
        )
    }
    pub(super) fn destructor(&mut self, ty: TyId) -> Result<Option<GlueId>, Error> {
        if let Some(&id) = self.destructors.get(&ty) {
            return Ok(Some(id));
        }
        let Some(destructor) = self.destructor_selection(ty)? else {
            return Ok(None);
        };
        let concrete = concrete_arguments(self.hir, &destructor.type_arguments);
        let id = self.insert(
            ty,
            GlueKind::Destructor {
                destructor,
                concrete,
            },
        )?;
        Ok(Some(id))
    }
    fn destructor_selection(
        &mut self,
        ty: TyId,
    ) -> Result<Option<hir::traits::MethodSelection>, Error> {
        let selected = hir::traits::select_drop(self.hir, ty)
            .map_err(|error| Error::new(error.to_string()))?;
        if let Some(selected) = &selected {
            hir::traits::check_bounds(self.hir, selected.definition, &selected.type_arguments)
                .map_err(|error| Error::new(error.to_string()))?;
        }
        Ok(selected)
    }
    pub(super) fn tail(&mut self, ty: TyId) -> Result<GlueId, Error> {
        if let Some(&id) = self.tails.get(&ty) {
            return Ok(id);
        }
        let (inner, count) = match self.hir.types.get(ty).clone() {
            Ty::Array { inner, length } => (inner, ArrayLength::Concrete(length)),
            Ty::SymbolicArray { inner, length } => (inner, ArrayLength::Deferred(length)),
            _ => {
                return Err(Error::new(
                    "array iterator has no array ownership type".into(),
                ));
            }
        };
        let element = self.resolve(inner, 0)?;
        self.insert(ty, GlueKind::ArrayTail { element, count })
    }
    fn structure(&mut self, ty: TyId, depth: usize) -> Result<GlueId, Error> {
        self.check_limit(depth)?;
        let kind = self.structural_kind(ty, depth + 1)?;
        self.insert(ty, kind)
    }
    fn structural_kind(&mut self, ty: TyId, depth: usize) -> Result<GlueKind, Error> {
        if let Some(inner) = crate::vector::element(self.hir, ty) {
            return Ok(GlueKind::Vector {
                element: self.resolve(inner, depth)?,
            });
        }
        if let Some((receiver, t)) = crate::channel::endpoint(self.hir, ty) {
            return Ok(GlueKind::Channel {
                receiver,
                element: self.resolve(t, depth)?,
            });
        }
        if crate::locks::guard(self.hir, ty).is_some() {
            return Ok(GlueKind::MutexGuard);
        }
        if crate::locks::condvar(self.hir, ty) {
            return Ok(GlueKind::Condvar);
        }
        if let Some(t) = crate::locks::element(self.hir, ty) {
            return Ok(GlueKind::Mutex {
                element: self.resolve(t, depth)?,
            });
        }
        if let Some((kind, inner)) = crate::shared::owner(self.hir, ty) {
            return Ok(match kind {
                crate::shared::Ownership::Strong => GlueKind::Shared {
                    element: self.resolve(inner, depth)?,
                },
                crate::shared::Ownership::Weak => GlueKind::Weak,
            });
        }
        if let Some(inner) = crate::owned::element(self.hir, ty) {
            if crate::owned::dynamic_element(self.hir, ty).is_some() {
                return Ok(GlueKind::ErasedOwned);
            }
            return Ok(GlueKind::Owned {
                element: self.resolve(inner, depth)?,
            });
        }
        if crate::tasks::task_arguments(self.hir, ty).is_some() {
            return Ok(GlueKind::TaskHandle);
        }
        if crate::supervised::owner(self.hir, ty) {
            return Ok(GlueKind::Supervisor);
        }
        if crate::supervised::element(self.hir, ty).is_some() {
            return Ok(GlueKind::Observation);
        }
        if !self.properties.get(ty).may_drop {
            return Ok(GlueKind::Trivial);
        }
        match self.hir.types.get(ty).clone() {
            Ty::Parameter { owner, index } => Ok(GlueKind::Parameter { owner, index }),
            Ty::Array { inner, length } => Ok(GlueKind::Array {
                element: self.resolve(inner, depth)?,
                count: length,
            }),
            Ty::SymbolicArray { inner, length } => Ok(GlueKind::SymbolicArray {
                element: self.resolve(inner, depth)?,
                count: length,
            }),
            Ty::Named {
                definition,
                arguments,
            } => self.named(ty, definition, &arguments, depth),
            _ => Ok(GlueKind::Manual),
        }
    }
    fn named(
        &mut self,
        ty: TyId,
        definition: hir::DefId,
        arguments: &[GenericArg],
        depth: usize,
    ) -> Result<GlueKind, Error> {
        if let Some(fields) = self.properties.fields(ty) {
            let mut plans = Vec::with_capacity(fields.len());
            for (index, &field) in fields.iter().enumerate() {
                plans.push(FieldGlue {
                    field: index as u32,
                    glue: self.resolve(field, depth)?,
                });
            }
            return Ok(GlueKind::Record(plans));
        }
        let Some(enumeration) = self
            .hir
            .enums
            .iter()
            .find(|enumeration| enumeration.definition == definition)
        else {
            return Ok(GlueKind::Manual);
        };
        let variants = enumeration.variants.clone();
        let mut plans = Vec::with_capacity(variants.len());
        for variant in variants {
            plans.push(self.variant(variant, definition, arguments, depth)?);
        }
        Ok(GlueKind::Enum(plans))
    }
    fn variant(
        &mut self,
        variant: hir::DefId,
        owner: hir::DefId,
        arguments: &[GenericArg],
        depth: usize,
    ) -> Result<VariantGlue, Error> {
        let ty = self.hir.definitions[variant].ty;
        let fields = match self.hir.types.get(ty) {
            Ty::Function { parameters, .. } => parameters.clone(),
            _ => Vec::new(),
        };
        let mut plans = Vec::with_capacity(fields.len());
        for field in fields {
            let field = self
                .hir
                .types
                .substitute_generics(field, owner, arguments)
                .map_err(|error| Error::new(error.to_string()))?;
            plans.push(self.resolve(field, depth)?);
        }
        Ok(VariantGlue {
            variant,
            fields: plans,
        })
    }
    fn insert(&mut self, ty: TyId, kind: GlueKind) -> Result<GlueId, Error> {
        self.check_limit(0)?;
        Ok(self.append(Glue { ty, kind }))
    }

    /// Record the table entry and its lookup together, including when the
    /// editor restores a canonical segment at the same table position.
    pub(super) fn append(&mut self, glue: Glue) -> GlueId {
        let id = GlueId(self.entries.len() as u32);
        let lookup = match glue.kind {
            GlueKind::Destructor { .. } => &mut self.destructors,
            GlueKind::ArrayTail { .. } => &mut self.tails,
            _ => &mut self.indices,
        };
        lookup.insert(glue.ty, id);
        self.entries.push(glue);
        id
    }
    fn check_limit(&self, depth: usize) -> Result<(), Error> {
        if depth >= 64 || self.entries.len() >= LIMIT {
            return Err(Error::new("drop glue resource limit exceeded".into()));
        }
        Ok(())
    }
}

fn concrete_arguments(program: &hir::Program, arguments: &[GenericArg]) -> bool {
    let mut pending = Vec::new();
    if !add_arguments(program, arguments, &mut pending) {
        return false;
    }
    let mut seen = HashSet::new();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if seen.len() >= LIMIT {
            return false;
        }
        match program.types.get(ty) {
            Ty::Error | Ty::Parameter { .. } | Ty::SymbolicArray { .. } => return false,
            Ty::Reference { inner, .. }
            | Ty::Pointer { inner, .. }
            | Ty::Array { inner, .. }
            | Ty::Slice(inner)
            | Ty::ForAll { inner, .. } => pending.push(*inner),
            Ty::Named { arguments, .. } | Ty::Dynamic { arguments, .. }
                if !add_arguments(program, arguments, &mut pending) =>
            {
                return false;
            }
            Ty::Named { .. } | Ty::Dynamic { .. } => {}
            Ty::Function {
                parameters, result, ..
            } => {
                pending.extend(parameters);
                pending.push(*result);
            }
            _ => {}
        }
    }
    true
}
fn add_arguments(
    program: &hir::Program,
    arguments: &[GenericArg],
    pending: &mut Vec<TyId>,
) -> bool {
    for argument in arguments {
        match argument {
            GenericArg::Type(ty) => pending.push(*ty),
            GenericArg::Const(value) => {
                if !matches!(
                    program.types.const_term(*value).kind,
                    ConstKind::Value(ConstValue::Usize(_))
                ) {
                    return false;
                }
            }
            GenericArg::Lifetime(_) => {}
            GenericArg::Effect(row) => {
                if !program
                    .types
                    .generic_arguments_concrete(&[GenericArg::Effect(*row)])
                    .unwrap_or(false)
                {
                    return false;
                }
            }
        }
    }
    true
}
