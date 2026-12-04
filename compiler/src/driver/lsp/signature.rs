use super::{Span, quote, workspace::Workspace};
use crate::{
    hir::{self, DefId},
    source::SourceMap,
    symbol::Interner,
    syntax::{
        ast::ItemKind,
        lexer,
        token::{Keyword, Token, TokenKind as T},
    },
    types::{Ty, TyId},
};

struct CallSite {
    name: Span,
    receiver: Option<usize>,
    argument: usize,
}

impl Workspace {
    pub(super) fn signature_help(&self, cursor: Span) -> Option<String> {
        let (_, source, original) = self.original_span(cursor)?;
        let call = call_site(source.text().get(..original.start as usize)?)?;
        let name = source
            .text()
            .get(call.name.start as usize..call.name.end as usize)?;
        let span = self.mapped_span(cursor.file, call.name.start, call.name.end)?;
        let (view, id, ty) = self.callable_at(span, name, call.receiver)?;
        let program = view.program.as_ref()?;
        signature(
            view,
            program,
            id,
            name,
            ty,
            call.receiver.is_some(),
            call.argument,
        )
    }

    fn callable_at(
        &self,
        span: Span,
        name: &str,
        receiver: Option<usize>,
    ) -> Option<(&Self, Option<DefId>, TyId)> {
        if let Some((view, target)) = self.target_at(span)
            && let Some(program) = view.program.as_ref()
            && self
                .project(view, target.reference)
                .is_some_and(|(_, source, span)| source.slice(span) == name)
            && program.types.callable(target.ty).is_some()
        {
            return Some((view, target.callable, target.ty));
        }
        let receiver = self.receiver(span.file, receiver?)?;
        let id = *receiver.methods(name).get(name)?;
        Some((receiver.view, Some(id), receiver.program.definitions[id].ty))
    }
}

fn signature(
    view: &Workspace,
    program: &hir::Program,
    id: Option<DefId>,
    name: &str,
    ty: TyId,
    method: bool,
    active: usize,
) -> Option<String> {
    let Ty::Function {
        parameters, result, ..
    } = program.types.get(program.types.callable(ty)?)
    else {
        return None;
    };
    let symbols = &view.compilation.symbols;
    let declaration = id.and_then(|id| {
        let def = &program.definitions[id];
        view.compilation
            .ast
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Function(function)
                    if item.name.is_some_and(|name| name.span == def.span) =>
                {
                    Some(function)
                }
                _ => None,
            })
    });
    let skip = usize::from(method);
    let types = |ty| program.types.display(ty, symbols, &program.definitions);
    let mut labels: Vec<_> = parameters
        .iter()
        .enumerate()
        .skip(skip)
        .map(|(index, &ty)| {
            let display = types(ty);
            declaration
                .and_then(|f| f.parameters.get(index))
                .map_or_else(
                    || display.clone(),
                    |p| format!("{display} {}", symbols.get(p.name.symbol)),
                )
        })
        .collect();
    if declaration.is_some_and(|f| f.variadic) {
        labels.push("...".into());
    }
    let label = format!("{} {name}({})", types(*result), labels.join(", "));
    let active = active.min(labels.len().saturating_sub(1));
    let params = labels
        .iter()
        .map(|label| format!(r#"{{"label":{}}}"#, quote(label)))
        .collect::<Vec<_>>()
        .join(",");
    Some(format!(
        r#"{{"signatures":[{{"label":{},"parameters":[{params}]}}],"activeSignature":0,"activeParameter":{active}}}"#,
        quote(&label),
    ))
}

fn call_site(prefix: &str) -> Option<CallSite> {
    let mut sources = SourceMap::default();
    let file = sources.add("<signature>", prefix.to_owned()).ok()?;
    let tokens = lexer::lex(
        sources.file(file),
        &mut Interner::default(),
        &mut Vec::new(),
    );
    let mut stack = Vec::<(T, Option<CallSite>)>::new();
    for (at, token) in tokens.iter().enumerate() {
        match token.kind {
            T::LeftParen => stack.push((T::RightParen, callee(&tokens[..at]))),
            T::LeftBracket => stack.push((T::RightBracket, None)),
            T::LeftBrace => stack.push((T::RightBrace, None)),
            T::FormatStart => stack.push((T::FormatEnd, None)),
            T::FormatOpen => stack.push((T::FormatClose, None)),
            T::Less
                if stack.last().is_some_and(|(close, _)| *close == T::Greater)
                    || at > 0 && tokens[at - 1].kind == T::ColonColon =>
            {
                stack.push((T::Greater, None));
            }
            T::ShiftRight => {
                for _ in 0..2 {
                    close(&mut stack, T::Greater);
                }
            }
            T::Comma => {
                if let Some((_, Some(call))) = stack.last_mut() {
                    call.argument += 1;
                }
            }
            T::Semicolon if stack.last().is_some_and(|(_, site)| site.is_some()) => {
                // A semicolon cannot split an argument list. Recover from a
                // missing close parenthesis in an earlier statement.
                while stack.last().is_some_and(|(_, site)| site.is_some()) {
                    stack.pop();
                }
            }
            kind => close(&mut stack, kind),
        }
    }
    stack.into_iter().rev().find_map(|(_, call)| call)
}

fn close(stack: &mut Vec<(T, Option<CallSite>)>, kind: T) {
    if stack.last().is_some_and(|(close, _)| *close == kind) {
        stack.pop();
    }
}

fn callee(tokens: &[Token]) -> Option<CallSite> {
    let tokens = before_generics(tokens)?;
    let (name, before) = tokens.split_last()?;
    if !matches!(name.kind, T::Ident(_) | T::Keyword(Keyword::Spawn)) {
        return None;
    }
    let receiver = match before {
        [.., receiver, dot] if dot.kind == T::Dot => Some(receiver.span.end as usize),
        _ => None,
    };
    Some(CallSite {
        name: name.span,
        receiver,
        argument: 0,
    })
}

fn before_generics(tokens: &[Token]) -> Option<&[Token]> {
    if !matches!(tokens.last()?.kind, T::Greater | T::ShiftRight) {
        return Some(tokens);
    }
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate().rev() {
        match token.kind {
            T::Greater => depth += 1,
            T::ShiftRight => depth += 2,
            T::Less => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return (at > 0 && tokens[at - 1].kind == T::ColonColon)
                        .then(|| &tokens[..at - 1]);
                }
            }
            _ => {}
        }
    }
    None
}
