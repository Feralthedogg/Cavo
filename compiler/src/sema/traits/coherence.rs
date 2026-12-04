use super::*;
use crate::{
    ctfe,
    hir::traits::AssociatedTypes,
    types::{ConstKind, GenericArg, TypeContext},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Head {
    Named(DefId),
    Reference(bool),
    Pointer(bool),
    Array,
    Slice,
    Function,
    Other(std::mem::Discriminant<Ty>),
    Variable,
}

struct NormalizedImpl {
    target: TyId,
    trait_args: Option<Vec<GenericArg>>,
}

impl Context<'_> {
    pub(super) fn reject_overlapping_implementations(&mut self) {
        let normalized = self.normalize_implementations();
        let mut by_head: HashMap<(Option<DefId>, Head), Vec<usize>> = HashMap::new();
        let mut by_trait: HashMap<Option<DefId>, Vec<usize>> = HashMap::new();
        let mut remaining = 200_000usize;
        for (right, current) in normalized.iter().enumerate() {
            let implementation = &self.program.implementations[right];
            let trait_id = implementation
                .trait_ref
                .as_ref()
                .map(|reference| reference.definition);
            let target_head = head(
                &self.program.associated,
                self.program.types.get(current.target),
            );
            let candidates = overlap_candidates(&by_head, &by_trait, trait_id, target_head);
            for left in candidates {
                if remaining == 0 {
                    self.error(
                        "E-IMPL-LIMIT",
                        "implementation coherence exceeds its work limit",
                        self.definition(self.program.implementations[right].definition)
                            .span,
                    );
                    return;
                }
                if may_overlap(&self.program, &normalized, left, right, &mut remaining) {
                    self.error(
                        "E-IMPL-OVERLAP",
                        "implementations may overlap; specialization is not supported",
                        self.definition(self.program.implementations[right].definition)
                            .span,
                    );
                }
            }
            by_head
                .entry((trait_id, target_head))
                .or_default()
                .push(right);
            by_trait.entry(trait_id).or_default().push(right);
        }
    }

    fn normalize_implementations(&mut self) -> Vec<NormalizedImpl> {
        let count = self.program.implementations.len();
        let mut normalized = Vec::with_capacity(count);
        for index in 0..count {
            let implementation = self.program.implementations[index].clone();
            let target = self.normalize_for_coherence(implementation.target);
            let trait_args = implementation.trait_ref.map(|reference| {
                reference
                    .arguments
                    .into_iter()
                    .map(|argument| match argument {
                        GenericArg::Type(ty) => GenericArg::Type(self.normalize_for_coherence(ty)),
                        other => other,
                    })
                    .collect()
            });
            normalized.push(NormalizedImpl { target, trait_args });
        }
        normalized
    }

    fn normalize_for_coherence(&mut self, ty: TyId) -> TyId {
        ctfe::normalize_type_constants(&mut self.program, ty, ctfe::Limits::default()).unwrap_or(ty)
    }
}

fn overlap_candidates(
    by_head: &HashMap<(Option<DefId>, Head), Vec<usize>>,
    by_trait: &HashMap<Option<DefId>, Vec<usize>>,
    trait_id: Option<DefId>,
    target_head: Head,
) -> Vec<usize> {
    if target_head == Head::Variable {
        by_trait.get(&trait_id).cloned().unwrap_or_default()
    } else {
        by_head
            .get(&(trait_id, target_head))
            .into_iter()
            .flatten()
            .chain(
                by_head
                    .get(&(trait_id, Head::Variable))
                    .into_iter()
                    .flatten(),
            )
            .copied()
            .collect()
    }
}

fn head(associated: &AssociatedTypes, ty: &Ty) -> Head {
    match ty {
        Ty::Parameter { .. } => Head::Variable,
        Ty::Named { definition, .. } if associated.members.contains_key(definition) => {
            Head::Variable
        }
        Ty::Named { definition, .. }
        | Ty::Dynamic {
            trait_definition: definition,
            ..
        } => Head::Named(*definition),
        Ty::Reference { mutable, .. } => Head::Reference(*mutable),
        Ty::Pointer { constant, .. } => Head::Pointer(*constant),
        Ty::Array { .. } | Ty::SymbolicArray { .. } => Head::Array,
        Ty::Slice(_) => Head::Slice,
        Ty::Function { .. } | Ty::ForAll { .. } => Head::Function,
        _ => Head::Other(std::mem::discriminant(ty)),
    }
}

fn may_overlap(
    program: &hir::Program,
    normalized: &[NormalizedImpl],
    left: usize,
    right: usize,
    remaining: &mut usize,
) -> bool {
    let left_impl = &program.implementations[left];
    let right_impl = &program.implementations[right];
    if left_impl.trait_ref.is_none()
        && !left_impl.methods.iter().any(|a| {
            right_impl.methods.iter().any(|b| {
                program.definitions[a.implementation].name
                    == program.definitions[b.implementation].name
            })
        })
    {
        return false;
    }
    let mut matcher = Overlap {
        types: &program.types,
        associated: &program.associated,
        remaining,
    };
    if !matcher.ty(normalized[left].target, normalized[right].target, 0) {
        return false;
    }
    match (&normalized[left].trait_args, &normalized[right].trait_args) {
        (Some(left), Some(right)) => matcher.arguments(left, right, 0),
        (None, None) => true,
        _ => false,
    }
}

struct Overlap<'a, 'b> {
    types: &'a TypeContext,
    associated: &'a AssociatedTypes,
    remaining: &'b mut usize,
}
impl Overlap<'_, '_> {
    fn is_open(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Parameter { .. })
            || matches!(ty, Ty::Named { definition, .. } if self.associated.members.contains_key(definition))
    }

    fn ty(&mut self, left: TyId, right: TyId, depth: usize) -> bool {
        if *self.remaining == 0 || depth >= 128 {
            return true;
        }
        *self.remaining -= 1;
        if left == right {
            return true;
        }
        let (left, right) = (self.types.get(left), self.types.get(right));
        // Both sides have universally quantified parameters or unresolved
        // associated projections. Treating only one side as a pattern can miss
        // intersections such as Pair<T,i32>/Pair<u32,U> or Source::Item<T>/i32.
        if self.is_open(left) || self.is_open(right) {
            return true;
        }
        if head(self.associated, left) != head(self.associated, right) {
            return false;
        }
        match (left, right) {
            (Ty::Named { arguments: a, .. }, Ty::Named { arguments: b, .. })
            | (Ty::Dynamic { arguments: a, .. }, Ty::Dynamic { arguments: b, .. }) => {
                self.arguments(a, b, depth + 1)
            }
            (Ty::Reference { inner: a, .. }, Ty::Reference { inner: b, .. })
            | (Ty::Pointer { inner: a, .. }, Ty::Pointer { inner: b, .. })
            | (Ty::Slice(a), Ty::Slice(b)) => self.ty(*a, *b, depth + 1),
            (
                Ty::Array {
                    inner: a,
                    length: al,
                },
                Ty::Array {
                    inner: b,
                    length: bl,
                },
            ) => al == bl && self.ty(*a, *b, depth + 1),
            (Ty::SymbolicArray { inner: a, .. }, Ty::Array { inner: b, .. })
            | (Ty::Array { inner: a, .. }, Ty::SymbolicArray { inner: b, .. })
            | (Ty::SymbolicArray { inner: a, .. }, Ty::SymbolicArray { inner: b, .. }) => {
                self.ty(*a, *b, depth + 1)
            }
            (Ty::Function { .. } | Ty::ForAll { .. }, Ty::Function { .. } | Ty::ForAll { .. }) => {
                true
            }
            _ => left == right,
        }
    }

    fn arguments(&mut self, left: &[GenericArg], right: &[GenericArg], depth: usize) -> bool {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(&left, &right)| match (left, right) {
                    (GenericArg::Type(left), GenericArg::Type(right)) => {
                        self.ty(left, right, depth + 1)
                    }
                    (GenericArg::Const(left), GenericArg::Const(right)) => match (
                        &self.types.const_term(left).kind,
                        &self.types.const_term(right).kind,
                    ) {
                        (ConstKind::Value(left), ConstKind::Value(right)) => left == right,
                        _ => true,
                    },
                    (GenericArg::Lifetime(_), GenericArg::Lifetime(_)) => true,
                    (GenericArg::Effect(left), GenericArg::Effect(right)) => {
                        let left = self.types.effect_row(left);
                        let right = self.types.effect_row(right);
                        // Symbolic rows may coincide after substitution.
                        !left.terms.is_empty()
                            || !right.terms.is_empty()
                            || left.fixed == right.fixed
                    }
                    _ => false,
                })
    }
}
