use super::*;
use std::collections::HashSet;

#[derive(Clone, Copy)]
pub(crate) enum RegionObligation {
    Call,
    Type,
}

/// Explicit premises and structural edges have the same transitive meaning.
/// Missing evidence is false; it never invents a static or equivalent lifetime.
pub(crate) fn region_outlives(
    longer: Region,
    shorter: Region,
    relations: &[(Region, Region)],
) -> bool {
    if longer == Region::Static || longer == shorter {
        return true;
    }
    let mut pending = vec![longer];
    let mut seen = HashSet::new();
    while let Some(from) = pending.pop() {
        if !seen.insert(from) {
            continue;
        }
        if seen.len() > 4096 {
            return false;
        }
        for &(source, target) in relations {
            if source == from {
                if target == shorter {
                    return true;
                }
                pending.push(target);
            }
        }
    }
    false
}

impl TypeContext {
    pub(crate) fn declare_outlives(&mut self, owner: DefId, longer: Region, shorter: Region) {
        let edges = self.outlives.entry(owner).or_default();
        if !edges.contains(&(longer, shorter)) {
            edges.push((longer, shorter));
        }
    }
    pub(crate) fn declared_outlives(&self, owner: DefId) -> &[(Region, Region)] {
        self.outlives.get(&owner).map_or(&[], Vec::as_slice)
    }
    pub(crate) fn proves_outlives(&self, longer: Region, shorter: Region) -> bool {
        let relations = if let Region::Named { owner, .. } = longer {
            self.declared_outlives(owner)
        } else {
            &[]
        };
        region_outlives(longer, shorter, relations)
    }
    pub(crate) fn check_lifetime_bounds(
        &mut self,
        owner: DefId,
        arguments: &[GenericArg],
        mode: RegionObligation,
    ) -> Result<(), ConstError> {
        for (longer, shorter) in self.declared_outlives(owner).to_vec() {
            let GenericArg::Lifetime(longer) =
                self.substitute_arg(GenericArg::Lifetime(longer), owner, arguments)?
            else {
                return Err(ConstError::Kind);
            };
            let GenericArg::Lifetime(shorter) =
                self.substitute_arg(GenericArg::Lifetime(shorter), owner, arguments)?
            else {
                return Err(ConstError::Kind);
            };
            if self.proves_outlives(longer, shorter) {
                continue;
            }
            // Calls validate inferred lifetimes against actual argument origins.
            // Nominal declarations have no call boundary to discharge this debt.
            if matches!(mode, RegionObligation::Call)
                && (matches!(longer, Region::Infer(_)) || matches!(shorter, Region::Infer(_)))
            {
                continue;
            }
            return Err(ConstError::Unresolved);
        }
        Ok(())
    }
}
