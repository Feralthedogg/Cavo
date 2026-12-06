use super::IndentEdit;
use crate::{
    source::{SourceFile, Span},
    syntax::{
        ast::{Ast, ExprKind},
        token::{Keyword, Token, TokenKind},
    },
};

const INDENT: usize = 4;

pub(super) fn edits(file: &SourceFile, mut tokens: &[Token], ast: &Ast) -> Vec<IndentEdit> {
    if tokens.len() == 1 {
        return Vec::new();
    }
    let mut layout = Layout::default();
    let mut edits = Vec::new();
    let lines = file.line_starts();
    let origins = continuation_origins(lines, tokens, ast);
    for (line, &offset) in lines.iter().enumerate() {
        let end = lines
            .get(line + 1)
            .copied()
            .unwrap_or(file.text().len() as u32);
        let count = tokens
            .iter()
            .take_while(|token| token.span.start < end)
            .count();
        let (line_tokens, remaining) = tokens.split_at(count);
        tokens = remaining;
        if let Some(first) = line_tokens.first() {
            let indentation = layout.indentation(line_tokens, origins[line].checked_sub(1));
            let prefix = &file.text().as_bytes()[offset as usize..first.span.start as usize];
            if layout.formats == 0
                && let Some(spaces) = indentation.replacement(prefix)
            {
                edits.push(IndentEdit {
                    line,
                    offset: offset as usize,
                    before: prefix.len(),
                    spaces,
                });
            }
            layout.advance(line, line_tokens, indentation);
        }
    }
    edits
}

// A declaration, expression or match arm can continue without an open grouping
// delimiter. Keep the latest such starting line that still covers each line.
fn continuation_origins(lines: &[u32], tokens: &[Token], ast: &Ast) -> Vec<usize> {
    let mut ends = vec![0; lines.len()];
    let mut cover = |span: Span| {
        let start = lines.partition_point(|&offset| offset <= span.start) - 1;
        if lines.get(start + 1).is_some_and(|&next| next < span.end) {
            let end = lines.partition_point(|&offset| offset < span.end) - 1;
            ends[start] = ends[start].max(end);
        }
    };
    for item in &ast.items {
        let mut span = item.span;
        if let Some(attribute) = item.attributes.last() {
            let after = tokens.partition_point(|token| token.span.start < attribute.span.end);
            if let Some(token) = tokens.get(after) {
                span.start = token.span.start;
            }
        }
        cover(span);
    }
    for statement in &ast.statements {
        cover(statement.span);
    }
    for ty in &ast.types {
        cover(ty.span);
    }
    for expression in &ast.expressions {
        cover(expression.span);
        if let ExprKind::Match { arms, .. } = &expression.kind {
            for arm in arms {
                cover(arm.pattern.span.join(ast.expr(arm.value).span));
            }
        }
    }
    mark_origins(&mut ends);
    ends
}

fn mark_origins(ends: &mut [usize]) {
    let mut active = Vec::<(usize, usize)>::new();
    for (line, end) in ends.iter_mut().enumerate() {
        while active.last().is_some_and(|&(_, end)| end < line) {
            active.pop();
        }
        let origin = active.last().map_or(0, |&(start, _)| start + 1);
        if *end > line {
            active.push((line, *end));
        }
        // Store one-based origins so zero can represent a line without a continuation.
        *end = origin;
    }
}

#[derive(Default)]
struct Layout {
    delimiters: Vec<Delimiter>,
    formats: usize,
}

#[derive(Clone, Copy)]
struct Delimiter {
    closing: TokenKind,
    line: usize,
    anchor: usize,
}

#[derive(Clone, Copy)]
struct LineIndent {
    minimum: usize,
    block_anchor: usize,
    keep_alignment: bool,
}

impl Layout {
    fn indentation(&self, tokens: &[Token], origin: Option<usize>) -> LineIndent {
        let closing = tokens
            .iter()
            .zip(self.delimiters.iter().rev())
            .take_while(|(token, group)| token.kind == group.closing)
            .last();
        if let Some((_, group)) = closing {
            return LineIndent {
                minimum: group.anchor,
                block_anchor: group.anchor,
                keep_alignment: false,
            };
        }
        let group = self.delimiters.last();
        let base = group.map_or(0, |group| group.anchor + INDENT);
        let continued = origin.is_some_and(|start| group.is_none_or(|group| group.line < start));
        let clause_starts_block = matches!(tokens[0].kind, TokenKind::LeftBrace);
        let else_clause = matches!(tokens[0].kind, TokenKind::Keyword(Keyword::Else));
        let extra = if continued && !clause_starts_block && !else_clause {
            INDENT
        } else {
            0
        };
        LineIndent {
            minimum: base + extra,
            block_anchor: base,
            keep_alignment: !clause_starts_block
                && (continued || group.is_some_and(|group| group.closing != TokenKind::RightBrace)),
        }
    }

    fn advance(&mut self, line: usize, tokens: &[Token], indentation: LineIndent) {
        use TokenKind as T;
        let mut anchor = indentation.minimum;
        let mut block_anchor = indentation.block_anchor;
        for token in tokens {
            match token.kind {
                T::FormatStart => self.formats += 1,
                T::FormatEnd => self.formats = self.formats.saturating_sub(1),
                _ if self.formats > 0 => {}
                T::LeftParen | T::LeftBracket | T::LeftBrace => {
                    let (closing, anchor) = match token.kind {
                        T::LeftParen => (T::RightParen, anchor),
                        T::LeftBracket => (T::RightBracket, anchor),
                        _ => (T::RightBrace, block_anchor),
                    };
                    self.delimiters.push(Delimiter {
                        closing,
                        line,
                        anchor,
                    });
                }
                T::RightParen | T::RightBracket | T::RightBrace => {
                    if let Some(group) = self.delimiters.pop_if(|group| group.closing == token.kind)
                        && group.line != line
                    {
                        // A block after a multiline header belongs to the header's start.
                        anchor = group.anchor;
                        block_anchor = group.anchor;
                    }
                }
                _ => {}
            }
        }
    }
}

impl LineIndent {
    fn replacement(self, prefix: &[u8]) -> Option<usize> {
        let mut columns = 0;
        let mut tabs = false;
        for &byte in prefix {
            match byte {
                b' ' => columns += 1,
                b'\t' => {
                    columns = (columns / INDENT + 1) * INDENT;
                    tabs = true;
                }
                _ => return None,
            }
        }
        let spaces = if self.keep_alignment {
            self.minimum.max(columns)
        } else {
            self.minimum
        };
        (tabs || spaces != prefix.len()).then_some(spaces)
    }
}
