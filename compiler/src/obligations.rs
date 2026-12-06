use crate::{
    diagnostic::{self, Diagnostic},
    hir::{self, DefId, DefinitionKind, ExprId, ExprKind, StmtKind},
    source::SourceMap,
    symbol::{Interner, Symbol},
    syntax::token::TokenKind,
    types::{Ty, TyId},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Resources {
    pub required: BTreeSet<DefId>,
    pub finisher: Option<Symbol>,
}

pub(crate) fn collect(
    program: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    diagnostics: &mut Vec<Diagnostic>,
    warnings: &mut Vec<Diagnostic>,
) {
    for (index, definition) in program.definitions.iter().enumerate() {
        let id = DefId(index as u32);
        for attribute in &definition.attributes {
            if symbols.get(attribute.name) == "must_finish" {
                if resource(program, id, attribute) {
                    program.obligations.required.insert(id);
                } else {
                    diagnostic::report(
                        diagnostics,
                        Diagnostic::error(
                            "E-RESOURCE-ATTRIBUTE",
                            "`@must_finish` requires a resource type with a checked Drop fallback",
                            attribute.span,
                        ),
                    );
                }
            }
        }
    }
    validate_finishers(program, symbols, diagnostics);
    warn_discarded(program, symbols, sources, diagnostics, warnings);
}

fn resource(program: &hir::Program, id: DefId, attribute: &hir::Attribute) -> bool {
    let definition = &program.definitions[id];
    attribute.arguments.is_empty()
        && matches!(definition.kind, DefinitionKind::Record | DefinitionKind::Enum)
        && program.implementations.iter().any(|implementation| {
            !implementation.negative
                && matches!(program.types.get(implementation.target), Ty::Named { definition, .. } if *definition == id)
                && implementation.trait_ref.as_ref().is_some_and(|reference|
                    program.traits.iter().any(|trait_| trait_.definition == reference.definition
                        && trait_.language_item == Some(hir::traits::LanguageItem::Drop)))
        })
}

fn validate_finishers(
    program: &mut hir::Program,
    symbols: &Interner,
    errors: &mut Vec<Diagnostic>,
) {
    let Some(marker) = symbols.lookup("finishes") else {
        return;
    };
    for (index, definition) in program.definitions.iter().enumerate() {
        if let Some(attribute) = definition
            .attributes
            .iter()
            .find(|attribute| attribute.name == marker)
            && (!attribute.arguments.is_empty()
                || !valid_finisher(program, DefId(index as u32), symbols))
        {
            diagnostic::report(
                errors,
                Diagnostic::error(
                    "E-RESOURCE-ATTRIBUTE",
                    "`@finishes` requires an owned receiver and a checked body in the resource's module",
                    attribute.span,
                ),
            );
        }
    }
    program.obligations.finisher = Some(marker);
}

fn valid_finisher(program: &hir::Program, method: DefId, symbols: &Interner) -> bool {
    let valid_receiver = |ty: TyId| {
        matches!(program.types.get(ty), Ty::Named { definition, .. }
            if program.obligations.required.contains(definition)
                && program.definitions[*definition].module == program.definitions[method].module)
    };
    if program.modular.imported.contains_key(&method) {
        let mut ty = program.definitions[method].ty;
        while let Ty::ForAll { inner, .. } = program.types.get(ty) {
            ty = *inner;
        }
        return matches!(
            program.types.get(ty),
            Ty::Function { parameters, .. } if parameters.first().copied().is_some_and(valid_receiver)
        );
    }
    program.functions.iter().any(|function| {
        if function.definition != method {
            return false;
        }
        let Some(receiver) = function
            .parameters
            .first()
            .map(|&local| &function.locals[local])
        else {
            return false;
        };
        symbols.get(receiver.name) == "self" && valid_receiver(receiver.ty)
    })
}

fn warn_discarded(
    program: &hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    errors: &mut Vec<Diagnostic>,
    warnings: &mut Vec<Diagnostic>,
) {
    let Some(marker) = symbols.lookup("must_use") else {
        return;
    };
    let mut uses = BTreeMap::new();
    for (index, definition) in program.definitions.iter().enumerate() {
        if let Some(attribute) = definition
            .attributes
            .iter()
            .find(|attribute| attribute.name == marker)
        {
            let message = match attribute.arguments.as_slice() {
                [] => Some("this value must be used"),
                [token] if token.kind == TokenKind::String => Some(
                    sources
                        .file(token.span.file)
                        .slice(token.span)
                        .trim_matches('"'),
                ),
                _ => None,
            };
            if let Some(message) = message
                && matches!(
                    definition.kind,
                    DefinitionKind::Function | DefinitionKind::Record | DefinitionKind::Enum
                )
            {
                uses.insert(DefId(index as u32), (attribute.span, message));
            } else {
                diagnostic::report(
                    errors,
                    Diagnostic::error(
                        "E-MUST-USE-ATTRIBUTE",
                        "`@must_use` applies to a type or function and accepts an optional message",
                        attribute.span,
                    ),
                );
            }
        }
    }
    for function in &program.functions {
        for statement in &function.statements {
            if let StmtKind::Expression(value) = statement.kind
                && let Some((&(marked, reason), span)) = discarded(program, function, value, &uses)
            {
                diagnostic::report(
                    warnings,
                    Diagnostic::warning("W-MUST-USE", "unused result", span)
                        .primary_label(reason)
                        .label(marked, "result is marked must_use here")
                        .help(
                            "handle the result, bind it, or explicitly discard it with `_ = ...;`",
                        ),
                );
            }
        }
    }
}

fn discarded<'a>(
    program: &hir::Program,
    function: &hir::Function,
    value: ExprId,
    uses: &'a BTreeMap<DefId, (crate::source::Span, &str)>,
) -> Option<(&'a (crate::source::Span, &'a str), crate::source::Span)> {
    let expression = &function.expressions[value];
    let mut current = value;
    let owner = loop {
        match function.expressions[current].kind {
            ExprKind::Group(inner)
            | ExprKind::BlockValue {
                value: Some(inner), ..
            } => current = inner,
            ExprKind::Call { callee, .. } => {
                break match function.expressions[callee].kind {
                    ExprKind::Definition(id) => Some(id),
                    _ => None,
                };
            }
            ExprKind::DynCall { trait_method, .. } => break Some(trait_method),
            _ => break None,
        }
    };
    let type_owner = match program.types.get(expression.ty) {
        Ty::Named { definition, .. } => Some(*definition),
        _ => None,
    };
    if expression.ty == TyId::VOID {
        return None;
    }
    owner
        .into_iter()
        .chain(type_owner)
        .find_map(|id| uses.get(&id).map(|info| (info, expression.span)))
}
