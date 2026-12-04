use super::{
    const_generics::TypeScope,
    constants::ConstBindings,
    effect_aliases::{EffectName, effect_path_span},
    *,
};
use crate::{
    ctfe,
    modular::{DeclaredRow, EffectAliasUse, RowBound},
    syntax::token::{Token, TokenKind as T},
    types::{EffectRow, EffectRowId, EffectTerm},
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum RowContext {
    Callable,
    Declaration,
}

impl Context<'_> {
    pub(super) fn resolve_effect_argument(
        &mut self,
        syntax: &ast::EffectSyntax,
        scope: TypeScope<'_>,
        bindings: &ConstBindings,
    ) -> Result<EffectRowId, ctfe::Error> {
        let ast::EffectSyntaxKind::Union(atoms) = &syntax.kind else {
            return Ok(self.top_effect_row());
        };
        let mut row = EffectRow::default();
        let mut symbolic = Vec::new();
        for atom in atoms {
            match atom {
                ast::EffectAtom::Path(path) => {
                    let name = self.add_effect_name(&mut row, scope.owner, path)?;
                    if matches!(name, EffectName::Parameter(_)) {
                        symbolic.push(effect_path_span(path));
                    }
                }
                ast::EffectAtom::Drop { ty, span } => {
                    let ty = self.resolve_type_with_bindings(
                        *ty,
                        scope.module,
                        scope.owner,
                        scope.parameters,
                        bindings,
                    );
                    if ty == TyId::ERROR {
                        return Err(effect_error("drop requires a valid type", *span));
                    }
                    row.terms.insert(EffectTerm::Drop(ty));
                    symbolic.push(*span);
                }
            }
        }
        // A generated argument's span can be just a generic parameter name.
        // Only a source effect(...) expression owns an editable range.
        if let Some(edits) = &mut self.program.modular.interface_effects
            && self
                .sources
                .file(syntax.span.file)
                .slice(syntax.span)
                .ends_with(')')
            && let Some(first) = atoms.first()
        {
            let start = match first {
                ast::EffectAtom::Path(path) => path[0].span.start,
                ast::EffectAtom::Drop { span, .. } => span.start,
            };
            edits.row(
                Span::new(syntax.span.file, start, syntax.span.end - 1),
                &row,
                &symbolic,
            );
        }
        Ok(self.program.types.intern_effect_row(row))
    }

    pub(super) fn resolve_row_tokens(
        &mut self,
        owner: DefId,
        tokens: &[Token],
        drops: &[(Span, ast::TypeId)],
        span: Span,
    ) -> Result<EffectRowId, ctfe::Error> {
        match self
            .read_row(owner, tokens, drops, span, RowContext::Callable)?
            .bound
        {
            RowBound::Top => Ok(self.top_effect_row()),
            RowBound::Explicit(row) => Ok(row),
            RowBound::Implied => unreachable!("callable rows have no frame clauses"),
        }
    }

    pub(super) fn declared_row<'a>(
        &mut self,
        owner: DefId,
        attribute: &'a ast::Attribute,
    ) -> Result<DeclaredRow<'a>, ctfe::Error> {
        self.read_row(
            owner,
            &attribute.arguments,
            &attribute.drop_types,
            attribute.span,
            RowContext::Declaration,
        )
    }

    fn read_row<'a>(
        &mut self,
        owner: DefId,
        tokens: &'a [Token],
        drops: &[(Span, ast::TypeId)],
        span: Span,
        context: RowContext,
    ) -> Result<DeclaredRow<'a>, ctfe::Error> {
        let RowTokens::Terms(parts) = split_row_tokens(tokens, span)? else {
            return Ok(DeclaredRow {
                bound: RowBound::Top,
                frame: Vec::new(),
            });
        };
        let capture_source = self.program.modular.interface_effects.is_some();
        let mut row = EffectRow::default();
        let mut explicit = parts.is_empty();
        let mut frame = Vec::new();
        let mut symbolic = Vec::new();
        let mut uses = Vec::new();
        for part in parts {
            let span = token_span(part);
            match self.row_term(owner, part, drops, &mut row, context)? {
                RowTerm::Fixed => explicit = true,
                RowTerm::Alias(alias) => {
                    explicit = true;
                    if context == RowContext::Declaration {
                        uses.push(EffectAliasUse {
                            reference: span,
                            declaration: self.definition(alias).span,
                        });
                    }
                }
                RowTerm::Symbolic => {
                    explicit = true;
                    if capture_source {
                        symbolic.push(span);
                    }
                }
                RowTerm::Frame => {
                    frame.push(part);
                    if capture_source {
                        symbolic.push(span);
                    }
                }
            }
        }
        if !uses.is_empty() {
            self.program.modular.effect_alias_uses.insert(owner, uses);
        }
        let bound = if explicit {
            if let (Some(edits), Some(_)) =
                (&mut self.program.modular.interface_effects, tokens.first())
            {
                edits.row(token_span(tokens), &row, &symbolic);
            }
            RowBound::Explicit(self.program.types.intern_effect_row(row))
        } else {
            RowBound::Implied
        };
        Ok(DeclaredRow { bound, frame })
    }

    fn row_term(
        &mut self,
        owner: DefId,
        part: &[Token],
        drops: &[(Span, ast::TypeId)],
        row: &mut EffectRow,
        context: RowContext,
    ) -> Result<RowTerm, ctfe::Error> {
        if let Some((_, ty)) = drops.iter().find(|(span, _)| *span == part[0].span) {
            let parameters = self.parameters(owner);
            let ty = self.resolve_type(*ty, self.definition(owner).module, owner, &parameters);
            if ty == TyId::ERROR {
                return Err(effect_error("drop requires a valid type", token_span(part)));
            }
            row.terms.insert(EffectTerm::Drop(ty));
            return Ok(RowTerm::Symbolic);
        }
        let name;
        let qualified;
        let path = if let [
            Token {
                kind: T::Ident(symbol),
                span,
            },
        ] = part
        {
            name = Name {
                symbol: *symbol,
                span: *span,
            };
            Some(std::slice::from_ref(&name))
        } else {
            qualified = token_path(part);
            qualified.as_deref()
        };
        if let Some(path) = path {
            return match self.add_effect_name(row, owner, path) {
                Ok(EffectName::Builtin(_)) => Ok(RowTerm::Fixed),
                Ok(EffectName::Parameter(_)) => Ok(RowTerm::Symbolic),
                Ok(EffectName::Alias(alias)) => Ok(RowTerm::Alias(alias)),
                Err(_)
                    if context == RowContext::Declaration
                        && path.len() == 1
                        && self.symbols.get(path[0].symbol) != "effects"
                        && crate::modular::is_contract_attribute(
                            self.symbols.get(path[0].symbol),
                        ) =>
                {
                    Ok(RowTerm::Frame)
                }
                Err(error) => Err(error),
            };
        }
        if context == RowContext::Declaration {
            return Ok(RowTerm::Frame);
        }
        Err(effect_error(
            "expected an effect name, path, or drop(T)",
            token_span(part),
        ))
    }

    fn top_effect_row(&mut self) -> EffectRowId {
        self.program.types.intern_effect_row(EffectRow {
            fixed: crate::mir::effects::all_effects(),
            ..Default::default()
        })
    }
}

enum RowTokens<'a> {
    Top,
    Terms(Vec<&'a [Token]>),
}

fn split_row_tokens(tokens: &[Token], span: Span) -> Result<RowTokens<'_>, ctfe::Error> {
    let parts = crate::modular::chunks(tokens).map_err(|message| effect_error(message, span))?;
    if parts.len() > 256 {
        return Err(effect_error("effect row exceeds its term limit", span));
    }
    let wildcard = parts.iter().find_map(|part| match part {
        [token] if token.kind == T::Star => Some(token.span),
        _ => None,
    });
    match wildcard {
        Some(_) if parts.len() == 1 => Ok(RowTokens::Top),
        Some(star) => Err(effect_error(
            "the wildcard effect row must appear alone",
            star,
        )),
        None => Ok(RowTokens::Terms(parts)),
    }
}

enum RowTerm {
    Fixed,
    Alias(DefId),
    Symbolic,
    Frame,
}

fn token_path(tokens: &[Token]) -> Option<Vec<Name>> {
    let mut names = Vec::new();
    let mut path = tokens.iter();
    loop {
        let Token {
            kind: T::Ident(symbol),
            span,
        } = *path.next()?
        else {
            return None;
        };
        names.push(Name { symbol, span });
        match path.next() {
            Some(token) if token.kind == T::ColonColon => {}
            None => return Some(names),
            _ => return None,
        }
    }
}

fn token_span(tokens: &[Token]) -> Span {
    tokens[0]
        .span
        .join(tokens.last().expect("nonempty effect clause").span)
}

pub(super) fn effect_error(message: impl Into<String>, span: Span) -> ctfe::Error {
    ctfe::Error::new("E-EFFECT-DECL", message, span)
}
