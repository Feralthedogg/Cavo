use crate::mir::effects::{Effect, all_effects};
use std::collections::BTreeSet;

/// Source-level promises travel with the callable, including through a borrowed
/// or higher-ranked type. A missing row is Top, never a claim of purity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CallableEffects {
    pub upper: BTreeSet<Effect>,
    pub row: Option<super::EffectRowId>,
    pub requires_outlives: Vec<(super::Region, super::Region)>,
    pub bounded: bool,
    pub(crate) execution: ExecutionClass,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) enum ExecutionClass {
    #[default]
    Managed,
    Native,
    ThreadBound,
    Foreign(String),
}

impl ExecutionClass {
    pub(crate) fn tag(&self) -> &'static str {
        match self {
            Self::Managed => "managed",
            Self::Native => "native",
            Self::ThreadBound => "thread-bound",
            Self::Foreign(_) => "foreign",
        }
    }
    pub(crate) fn abi(&self) -> &str {
        if let Self::Foreign(abi) = self {
            abi
        } else {
            ""
        }
    }
}

impl Default for CallableEffects {
    fn default() -> Self {
        Self {
            upper: all_effects(),
            row: None,
            requires_outlives: Vec::new(),
            bounded: false,
            execution: ExecutionClass::Managed,
        }
    }
}

impl CallableEffects {
    pub(crate) fn include_checkpoint(&mut self, types: &mut super::TypeContext) {
        let effects = [Effect::Poll, Effect::Cancel];
        self.upper.extend(effects);
        if let Some(id) = self.row {
            let mut row = types.effect_row(id).clone();
            row.fixed.extend(effects);
            self.row = Some(types.intern_effect_row(row));
        }
    }

    pub(crate) fn refines(&self, expected: &Self, types: &super::TypeContext) -> bool {
        self.execution == expected.execution
            && types.callable_row_refines(self, expected)
            && (!expected.bounded || self.bounded)
            && self.lifetime_refines(expected)
    }

    pub(crate) fn lifetime_refines(&self, expected: &Self) -> bool {
        self.requires_outlives.iter().all(|&(longer, shorter)| {
            super::region_outlives(longer, shorter, &expected.requires_outlives)
        })
    }

    pub(crate) fn compatible(
        &self,
        expected: &Self,
        variance: i8,
        types: &super::TypeContext,
    ) -> bool {
        match variance.cmp(&0) {
            std::cmp::Ordering::Greater => self.refines(expected, types),
            std::cmp::Ordering::Less => expected.refines(self, types),
            std::cmp::Ordering::Equal => {
                self.refines(expected, types) && expected.refines(self, types)
            }
        }
    }

    fn lifetime_suffix(
        &self,
        types: &super::TypeContext,
        symbols: &crate::symbol::Interner,
        definitions: &[crate::hir::Definition],
    ) -> String {
        if self.requires_outlives.is_empty() {
            return String::new();
        }
        let requirements = self
            .requires_outlives
            .iter()
            .map(|&(a, b)| {
                format!(
                    "{}: {}",
                    types.display_argument(super::GenericArg::Lifetime(a), symbols, definitions),
                    types.display_argument(super::GenericArg::Lifetime(b), symbols, definitions)
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!(" [requires {requirements}]")
    }

    pub(super) fn suffix(
        &self,
        types: &super::TypeContext,
        symbols: &crate::symbol::Interner,
        definitions: &[crate::hir::Definition],
    ) -> String {
        let row = if let Some(id) = self.row {
            format!(
                " @{}",
                types
                    .display_effect_row(id, symbols, definitions)
                    .replacen("effect(", "effects(", 1)
            )
        } else if self.upper == all_effects() {
            String::new()
        } else {
            format!(
                " @effects({})",
                self.upper
                    .iter()
                    .map(|e| e.name())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        let row = format!("{row}{}", self.lifetime_suffix(types, symbols, definitions));
        let row = if self.execution == ExecutionClass::Managed {
            row
        } else {
            format!("{row} [{} {}]", self.execution.tag(), self.execution.abi())
        };
        if self.bounded {
            format!("{row} @bounded")
        } else {
            row
        }
    }
}

impl super::TypeContext {
    pub(crate) fn callable_bound(&self, ty: super::TyId) -> Option<&CallableEffects> {
        match self.get(self.callable(ty)?) {
            super::Ty::Function { effects, .. } => Some(effects),
            _ => None,
        }
    }

    pub(crate) fn callable(&self, mut ty: super::TyId) -> Option<super::TyId> {
        for _ in 0..128 {
            match self.get(ty) {
                super::Ty::Function { .. } => return Some(ty),
                super::Ty::ForAll { inner, .. } => ty = *inner,
                _ => return None,
            }
        }
        None
    }
}
