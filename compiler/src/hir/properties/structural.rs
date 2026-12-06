use crate::{
    hir,
    types::{Ty, TyId, TypeContext},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Shape {
    pub raw_pointers: bool,
    pub references: bool,
    pub may_drop: bool,
}

impl Shape {
    const SCALAR: Self = Self {
        raw_pointers: false,
        references: false,
        may_drop: false,
    };
    const UNKNOWN: Self = Self {
        references: true,
        may_drop: true,
        ..Self::SCALAR
    };
}

#[derive(PartialEq, Eq)]
pub(crate) struct Structural {
    values: Vec<Option<Shape>>,
    fields: Vec<Option<Vec<TyId>>>,
    record_fields: Vec<Option<Vec<TyId>>>,
    enum_fields: Vec<Option<(hir::DefId, Vec<TyId>)>>,
    variant_ranges: Vec<Option<(hir::DefId, std::ops::Range<usize>)>>,
    enum_variants: Vec<Option<Vec<hir::DefId>>>,
    remaining: usize,
    user_drop: Vec<bool>,
    unions: std::collections::HashSet<TyId>,
    resolved_types: usize,
    definitions_len: usize,
    implementations_len: usize,
}

impl Structural {
    pub fn compute(program: &mut hir::Program) -> Self {
        let mut properties = Self::new(program);
        properties.resolve_pending(program);
        properties
    }

    pub(crate) fn new(program: &hir::Program) -> Self {
        let (fields, variant_ranges) = declared_fields(program);
        let mut enum_variants = vec![None; program.definitions.len()];
        for enumeration in &program.enums {
            enum_variants[enumeration.definition.0 as usize] = Some(enumeration.variants.clone());
        }
        Self {
            values: Vec::new(),
            fields,
            record_fields: Vec::new(),
            enum_fields: Vec::new(),
            variant_ranges,
            enum_variants,
            remaining: 200_000,
            user_drop: Vec::new(),
            unions: Default::default(),
            resolved_types: 0,
            definitions_len: program.definitions.len(),
            implementations_len: program.implementations.len(),
        }
    }

    /// Transfer obligations query one nominal field shape at a time. Reference
    /// targets are resolved separately when the solver actually visits them.
    pub(crate) fn resolve_type(&mut self, program: &mut hir::Program, ty: TyId) {
        self.resolve(ty, program, &mut Vec::new());
    }

    fn covers_items(&self, program: &hir::Program) -> bool {
        self.definitions_len == program.definitions.len()
            && self.implementations_len == program.implementations.len()
    }

    pub fn covers(&self, program: &hir::Program) -> bool {
        self.covers_items(program) && self.resolved_types >= program.types.interned_type_count()
    }

    pub fn sync(&mut self, program: &mut hir::Program) {
        if !self.covers_items(program) {
            *self = Self::compute(program);
            return;
        }
        self.remaining = 200_000;
        self.resolve_pending(program);
    }

    fn resolve_pending(&mut self, program: &mut hir::Program) {
        let mut active = Vec::new();
        while let Some(ty) = program.types.type_in_intern_order(self.resolved_types) {
            self.resolved_types += 1;
            self.resolve(ty, program, &mut active);
        }
    }

    pub fn get(&self, ty: TyId) -> Shape {
        self.values
            .get(ty.0 as usize)
            .copied()
            .flatten()
            .unwrap_or(Shape::UNKNOWN)
    }

    pub fn user_drop(&self, ty: TyId) -> bool {
        self.user_drop.get(ty.0 as usize).copied().unwrap_or(false)
    }

    pub fn carries_origins(&self, ty: TyId) -> bool {
        let shape = self.get(ty);
        shape.references || shape.raw_pointers
    }

    pub fn raw_pointers(&self, ty: TyId) -> bool {
        self.get(ty).raw_pointers
    }

    pub fn union(&self, ty: TyId) -> bool {
        self.unions.contains(&ty)
    }

    pub fn record_field(&self, ty: TyId, index: u32, program: &hir::Program) -> bool {
        let Ty::Named { definition, .. } = program.types.get(ty) else {
            return false;
        };
        program.definitions[definition].kind == hir::DefinitionKind::Record
            && self.fields[definition.0 as usize]
                .as_ref()
                .is_some_and(|fields| (index as usize) < fields.len())
    }

    pub fn fields(&self, ty: TyId) -> Option<&[TyId]> {
        self.record_fields.get(ty.0 as usize)?.as_deref()
    }

    pub fn variant_fields(&self, ty: TyId, variant: hir::DefId) -> Option<&[TyId]> {
        let (owner, range) = self.variant_ranges.get(variant.0 as usize)?.as_ref()?;
        let (actual, fields) = self.enum_fields.get(ty.0 as usize)?.as_ref()?;
        (*owner == *actual).then(|| &fields[range.clone()])
    }

    pub fn enum_variants(&self, ty: TyId) -> Option<&[hir::DefId]> {
        let (definition, _) = self.enum_fields.get(ty.0 as usize)?.as_ref()?;
        self.enum_variants.get(definition.0 as usize)?.as_deref()
    }

    /// Compare the storage facts read by Drop for types retained by both
    /// revisions. The caller separately proves the retained type identities.
    pub(crate) fn same_drop_facts(
        &self,
        previous: &Self,
        types: &TypeContext,
        previous_types: &TypeContext,
    ) -> bool {
        self.variant_ranges == previous.variant_ranges
            && previous_types
                .interned_types()
                .map(|(ty, _)| ty)
                .filter(|&ty| types.active_type(ty))
                .all(|ty| {
                    let index = ty.0 as usize;
                    self.get(ty) == previous.get(ty)
                        && self.fields(ty) == previous.fields(ty)
                        && self.enum_fields.get(index).and_then(Option::as_ref)
                            == previous.enum_fields.get(index).and_then(Option::as_ref)
                })
    }

    fn resolve(&mut self, ty: TyId, program: &mut hir::Program, active: &mut Vec<TyId>) -> Shape {
        if self.remaining == 0 || active.len() >= 64 || active.contains(&ty) {
            return Shape::UNKNOWN;
        }
        if let Some(Some(value)) = self.values.get(ty.0 as usize) {
            return *value;
        }
        self.remaining -= 1;
        active.push(ty);
        let result = self.resolve_shape(ty, program, active);
        active.pop();
        if let Some(shape) = result {
            self.values.resize(program.types.values().len(), None);
            self.values[ty.0 as usize] = Some(shape);
        }
        result.unwrap_or(Shape::UNKNOWN)
    }

    fn resolve_shape(
        &mut self,
        ty: TyId,
        program: &mut hir::Program,
        active: &mut Vec<TyId>,
    ) -> Option<Shape> {
        let shape = match *program.types.get(ty) {
            Ty::Void
            | Ty::Bool
            | Ty::Char
            | Ty::Integer { .. }
            | Ty::Float { .. }
            | Ty::Function { .. }
            | Ty::ForAll { .. }
            // str contains UTF-8 bytes, not nested references or owned values.
            // Its surrounding &str descriptor retains the reference capability.
            | Ty::Str => Shape::SCALAR,
            Ty::Pointer { .. } => Shape {
                raw_pointers: true,
                ..Shape::SCALAR
            },
            Ty::Reference { .. } => Shape {
                references: true,
                ..Shape::SCALAR
            },
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
                self.resolve(inner, program, active)
            }
            Ty::Named { definition, .. } => {
                return self.resolve_named(ty, definition, program, active);
            }
            Ty::Parameter { owner, index } => Shape {
                raw_pointers: false,
                references: true,
                may_drop: !hir::traits::parameter_has_role(
                    program,
                    owner,
                    index,
                    hir::traits::LanguageItem::Copy,
                ),
            },
            Ty::Error | Ty::Dynamic { .. } => Shape::UNKNOWN,
        };
        Some(shape)
    }

    fn resolve_named(
        &mut self,
        ty: TyId,
        definition: hir::DefId,
        program: &mut hir::Program,
        active: &mut Vec<TyId>,
    ) -> Option<Shape> {
        if crate::owned::dynamic_element(program, ty).is_some() {
            return Some(Shape {
                may_drop: true,
                ..Shape::SCALAR
            });
        }
        let storage = crate::channel::element(program, ty)
            .or_else(|| crate::shared::logical_element(program, ty))
            .filter(|_| crate::locks::guard(program, ty).is_none())
            .or_else(|| crate::vector::element(program, ty));
        if let Some(element) = storage {
            return Some(Shape {
                may_drop: true,
                ..self.resolve(element, program, active)
            });
        }
        self.resolve_fields(ty, definition, program, active)
    }

    fn resolve_fields(
        &mut self,
        ty: TyId,
        definition: hir::DefId,
        program: &mut hir::Program,
        active: &mut Vec<TyId>,
    ) -> Option<Shape> {
        let definition_index = definition.0 as usize;
        let count = self.fields[definition_index].as_ref()?.len();
        let Ty::Named { arguments, .. } = program.types.get(ty) else {
            unreachable!("named field storage");
        };
        let arguments = arguments.clone();
        let builtin_drop =
            crate::locks::storage(program, ty) || crate::supervised::affine(program, ty);
        let user_drop = !builtin_drop && hir::traits::has_drop(program, ty);
        self.user_drop.resize(program.types.values().len(), false);
        self.user_drop[ty.0 as usize] = user_drop;
        let mut result = Shape {
            may_drop: user_drop || builtin_drop,
            ..Shape::SCALAR
        };
        let mut fields = Vec::with_capacity(count);
        for index in 0..count {
            let declared = self.fields[definition_index]
                .as_ref()
                .expect("declared fields")[index];
            if program.types.nesting(declared) > 128 {
                result.references = true;
                result.may_drop = true;
                fields.push(declared);
                continue;
            }
            let field = program.types.substitute(declared, definition, &arguments);
            fields.push(field);
            let shape = self.resolve(field, program, active);
            result.references |= shape.references;
            result.raw_pointers |= shape.raw_pointers;
            result.may_drop |= shape.may_drop;
        }
        self.remember_fields(ty, definition, fields, program);
        if crate::tasks::task_arguments(program, ty).is_some() {
            self.record_fields[ty.0 as usize] = None;
            result.references = true;
            result.may_drop = true;
        }
        Some(result)
    }

    fn remember_fields(
        &mut self,
        ty: TyId,
        definition: hir::DefId,
        fields: Vec<TyId>,
        program: &hir::Program,
    ) {
        let kind = program.definitions[definition].kind;
        let types = program.types.values().len();
        match kind {
            hir::DefinitionKind::Record | hir::DefinitionKind::Union => {
                self.record_fields.resize(types, None);
                self.record_fields[ty.0 as usize] = Some(fields);
            }
            hir::DefinitionKind::Enum => {
                self.enum_fields.resize(types, None);
                self.enum_fields[ty.0 as usize] = Some((definition, fields));
            }
            _ => {}
        }
        if kind == hir::DefinitionKind::Union {
            self.unions.insert(ty);
        }
    }
}

type DeclaredFields = Vec<Option<Vec<TyId>>>;
type VariantRanges = Vec<Option<(hir::DefId, std::ops::Range<usize>)>>;

fn declared_fields(program: &hir::Program) -> (DeclaredFields, VariantRanges) {
    let mut fields = vec![None; program.definitions.len()];
    let mut variants = vec![None; program.definitions.len()];
    for record in &program.records {
        fields[record.definition.0 as usize] =
            Some(record.fields.iter().map(|field| field.ty).collect());
    }
    for enumeration in &program.enums {
        let mut payloads = Vec::new();
        for &variant in &enumeration.variants {
            let start = payloads.len();
            if let Ty::Function { parameters, .. } =
                program.types.get(program.definitions[variant].ty)
            {
                payloads.extend(parameters);
            }
            variants[variant.0 as usize] = Some((enumeration.definition, start..payloads.len()));
        }
        fields[enumeration.definition.0 as usize] = Some(payloads);
    }
    (fields, variants)
}
