//! Normalize required constant arguments without instantiating function bodies.
use super::{Error, Limits, evaluate_term};
use crate::{
    hir,
    source::{FileId, Span},
    types::{GenericArg, Ty, TyId},
};
use std::collections::{HashMap, HashSet};

const RECURSIVE_ASSOCIATED: &str = "associated type definition is recursive";

pub fn normalize_type_constants(
    program: &mut hir::Program,
    ty: TyId,
    limits: Limits,
) -> Result<TyId, Error> {
    normalize_with_active(program, ty, limits, HashSet::new())
}

pub fn check_associated_cycle(
    program: &mut hir::Program,
    member: hir::DefId,
    arguments: Vec<GenericArg>,
    value: TyId,
    limits: Limits,
) -> Result<(), Error> {
    let active = HashSet::from([(member, arguments)]);
    match normalize_with_active(program, value, limits, active) {
        Ok(_) => Ok(()),
        Err(error)
            if error.code == "E-ASSOCIATED-TYPE" && error.message == RECURSIVE_ASSOCIATED =>
        {
            Err(error)
        }
        Err(_) => Ok(()),
    }
}

fn normalize_with_active(
    program: &mut hir::Program,
    ty: TyId,
    limits: Limits,
    active_associated: HashSet<(hir::DefId, Vec<GenericArg>)>,
) -> Result<TyId, Error> {
    let span = program
        .definitions
        .first()
        .map_or(Span::new(FileId(0), 0, 0), |definition| definition.span);
    if limits.pointer_bits != 64 {
        return Err(Error::new(
            "E-CONST-CONTEXT",
            "type-level constant terms require the selected 64-bit target",
            span,
        ));
    }
    Normalize {
        program,
        limits,
        span,
        remaining: 4096,
        memo: HashMap::new(),
        constants: HashMap::new(),
        active_associated,
    }
    .ty(ty, 0)
}

struct Normalize<'a> {
    program: &'a mut hir::Program,
    limits: Limits,
    span: Span,
    remaining: usize,
    memo: HashMap<TyId, TyId>,
    constants: HashMap<crate::types::ConstId, crate::types::ConstId>,
    active_associated: HashSet<(hir::DefId, Vec<GenericArg>)>,
}
impl Normalize<'_> {
    fn ty(&mut self, ty: TyId, depth: usize) -> Result<TyId, Error> {
        if let Some(&value) = self.memo.get(&ty) {
            return Ok(value);
        }
        if depth >= 128 || self.remaining == 0 {
            return Err(Error::new(
                "E-CONST-LIMIT",
                "constant type normalization exceeds its work limit",
                self.span,
            ));
        }
        self.remaining -= 1;
        let kind = self
            .program
            .types
            .values()
            .get(ty.0 as usize)
            .cloned()
            .ok_or_else(|| {
                Error::new(
                    "E-CONST-CONTEXT",
                    "constant type normalization received an invalid type",
                    self.span,
                )
            })?;
        let kind = self.children(kind, depth + 1)?;
        let value = self.program.types.intern(kind);
        self.memo.insert(ty, value);
        Ok(value)
    }
    fn children(&mut self, kind: Ty, depth: usize) -> Result<Ty, Error> {
        Ok(match kind {
            Ty::Reference {
                region,
                mutable,
                inner,
            } => Ty::Reference {
                region,
                mutable,
                inner: self.ty(inner, depth)?,
            },
            Ty::Pointer { constant, inner } => Ty::Pointer {
                constant,
                inner: self.ty(inner, depth)?,
            },
            Ty::Array { inner, length } => Ty::Array {
                inner: self.ty(inner, depth)?,
                length,
            },
            Ty::SymbolicArray { inner, length } => {
                let inner = self.ty(inner, depth)?;
                let length = self.constant(length)?;
                match self.program.types.const_usize(length) {
                    Some(length) => Ty::Array { inner, length },
                    None => Ty::SymbolicArray { inner, length },
                }
            }
            Ty::Slice(inner) => Ty::Slice(self.ty(inner, depth)?),
            Ty::ForAll { parameters, inner } => Ty::ForAll {
                parameters,
                inner: self.ty(inner, depth)?,
            },
            Ty::Named {
                definition,
                arguments,
            } => self.named(definition, arguments, depth)?,
            Ty::Dynamic {
                trait_definition,
                arguments,
            } => Ty::Dynamic {
                trait_definition,
                arguments: self.arguments(arguments, depth)?,
            },
            Ty::Function {
                parameters,
                result,
                effects,
            } => Ty::Function {
                effects,
                parameters: parameters
                    .into_iter()
                    .map(|ty| self.ty(ty, depth))
                    .collect::<Result<_, _>>()?,
                result: self.ty(result, depth)?,
            },
            other => other,
        })
    }

    fn named(
        &mut self,
        definition: hir::DefId,
        arguments: Vec<GenericArg>,
        depth: usize,
    ) -> Result<Ty, Error> {
        let arguments = self.arguments(arguments, depth)?;
        if !self.program.associated.members.contains_key(&definition) {
            return Ok(Ty::Named {
                definition,
                arguments,
            });
        }
        let key = (definition, arguments.clone());
        if !self.active_associated.insert(key.clone()) {
            return Err(Error::new(
                "E-ASSOCIATED-TYPE",
                RECURSIVE_ASSOCIATED,
                self.span,
            ));
        }
        let result = hir::traits::associated_value(self.program, definition, &arguments)
            .map_err(|error| Error::new("E-ASSOCIATED-TYPE", error.to_string(), self.span));
        let output = match result {
            Ok(Some(value)) => self
                .ty(value, depth)
                .map(|normalized| self.program.types.get(normalized).clone()),
            Ok(None) => Ok(Ty::Named {
                definition,
                arguments,
            }),
            Err(error) => Err(error),
        };
        self.active_associated.remove(&key);
        output
    }
    fn arguments(
        &mut self,
        arguments: Vec<GenericArg>,
        depth: usize,
    ) -> Result<Vec<GenericArg>, Error> {
        arguments
            .into_iter()
            .map(|argument| match argument {
                GenericArg::Effect(id) => self.effect_argument(id, depth).map(GenericArg::Effect),
                GenericArg::Type(ty) => self.ty(ty, depth).map(GenericArg::Type),
                GenericArg::Const(value) => self.constant(value).map(GenericArg::Const),
                GenericArg::Lifetime(_) => Ok(argument),
            })
            .collect()
    }
    fn effect_argument(
        &mut self,
        id: crate::types::EffectRowId,
        depth: usize,
    ) -> Result<crate::types::EffectRowId, Error> {
        let mut row = self.program.types.effect_row(id).clone();
        let mut terms = std::collections::BTreeSet::new();
        for term in row.terms {
            terms.insert(match term {
                crate::types::EffectTerm::Drop(ty) => {
                    crate::types::EffectTerm::Drop(self.ty(ty, depth)?)
                }
                other => other,
            });
        }
        row.terms = terms;
        Ok(self.program.types.intern_effect_row(row))
    }
    fn constant(&mut self, id: crate::types::ConstId) -> Result<crate::types::ConstId, Error> {
        if let Some(&value) = self.constants.get(&id) {
            return Ok(value);
        }
        if matches!(
            self.program.types.const_term(id).kind,
            crate::types::ConstKind::Value(_)
        ) {
            return Ok(id);
        }
        let concrete = self
            .program
            .types
            .generic_arguments_concrete(&[GenericArg::Const(id)])
            .map_err(|error| Error::new("E-CONST-LIMIT", error.to_string(), self.span))?;
        let value = if concrete {
            evaluate_term(self.program, id, self.limits)?
        } else {
            id
        };
        self.constants.insert(id, value);
        Ok(value)
    }
}
