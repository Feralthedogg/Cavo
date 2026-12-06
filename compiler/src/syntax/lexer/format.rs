use super::*;

const FORMAT_SYMBOLS: &[&str] = &[
    "std",
    "fmt",
    "arguments",
    "styled_arguments",
    "spec",
    "piece_text",
    "piece_signed",
    "piece_unsigned",
    "piece_bool",
    "piece_float32",
    "piece_float64",
    "FormatEnd",
    "DebugPart",
    "DisplayPart",
    "FormatCons",
    "DebugArguments",
    "head",
    "tail",
    "plan",
    "value",
    "piece",
    "style",
];

#[derive(Default)]
struct Hole {
    braces: usize,
    parentheses: usize,
    brackets: usize,
    ends_expression: bool,
}

impl Hole {
    fn top(&self) -> bool {
        self.braces == 0 && self.parentheses == 0 && self.brackets == 0
    }

    fn token(&mut self, kind: TokenKind) {
        match kind {
            TokenKind::LeftBrace => self.braces += 1,
            TokenKind::RightBrace => self.braces = self.braces.saturating_sub(1),
            TokenKind::LeftParen => self.parentheses += 1,
            TokenKind::RightParen => self.parentheses = self.parentheses.saturating_sub(1),
            TokenKind::LeftBracket => self.brackets += 1,
            TokenKind::RightBracket => self.brackets = self.brackets.saturating_sub(1),
            _ => {}
        }
        self.ends_expression = matches!(
            kind,
            TokenKind::Ident(_)
                | TokenKind::Integer
                | TokenKind::Float
                | TokenKind::String
                | TokenKind::Char
                | TokenKind::ByteString
                | TokenKind::Byte(_)
                | TokenKind::RightBrace
                | TokenKind::RightParen
                | TokenKind::RightBracket
                | TokenKind::Question
                | TokenKind::FormatEnd
                | TokenKind::Keyword(Keyword::True | Keyword::False | Keyword::Null)
        );
    }
}

impl Lexer<'_> {
    pub(super) fn format_string(&mut self, tokens: &mut Vec<Token>) {
        let start = self.offset;
        if self.formats >= 64 {
            self.error(
                "E-FORMAT-LIMIT",
                "format string nesting limit exceeded",
                start,
            );
            self.offset += 1;
            self.quoted(start, b'"');
            return;
        }
        for name in FORMAT_SYMBOLS {
            self.symbols.intern(name);
        }
        self.offset += 2;
        tokens.push(Token {
            kind: TokenKind::FormatStart,
            span: self.span(start),
        });
        self.formats += 1;
        self.format_text(tokens, start);
        self.formats -= 1;
    }

    fn format_text(&mut self, tokens: &mut Vec<Token>, opening: usize) {
        let mut start = self.offset;
        while let Some(byte) = self.peek() {
            match byte {
                b'"' => {
                    self.text_token(tokens, start);
                    let quote = self.offset;
                    self.offset += 1;
                    tokens.push(Token {
                        kind: TokenKind::FormatEnd,
                        span: self.span(quote),
                    });
                    return;
                }
                b'\\' => self.escape(start),
                b'{' | b'}' if self.bytes().get(self.offset + 1) == Some(&byte) => self.offset += 2,
                b'{' => {
                    self.text_token(tokens, start);
                    let brace = self.offset;
                    self.offset += 1;
                    tokens.push(Token {
                        kind: TokenKind::FormatOpen,
                        span: self.span(brace),
                    });
                    if !self.format_code(tokens, brace) {
                        return;
                    }
                    start = self.offset;
                }
                b'}' => {
                    let brace = self.offset;
                    self.offset += 1;
                    self.error(
                        "E-FORMAT-BRACE",
                        "a literal closing brace must be written as }}",
                        brace,
                    );
                }
                b'\n' | b'\r' => break,
                _ => {
                    self.offset += self.text[self.offset..]
                        .chars()
                        .next()
                        .expect("format text")
                        .len_utf8()
                }
            }
        }
        self.error("E-FORMAT-DELIMITER", "unterminated format string", opening);
        self.format_end(tokens, self.offset);
    }

    fn format_code(&mut self, tokens: &mut Vec<Token>, opening: usize) -> bool {
        let mut hole = Hole::default();
        let token_start = tokens.len() - 1;
        let diagnostic_start = self.diagnostics.len();
        while self.offset < self.bytes().len() {
            self.trivia();
            if hole.top()
                && (self.peek() == Some(b';') || self.peek() == Some(b'"') && hole.ends_expression)
            {
                self.recover_hole(tokens, opening, token_start, diagnostic_start);
                return false;
            }
            let Some(token) = self.next_token(tokens) else {
                if tokens
                    .last()
                    .is_some_and(|token| token.kind == TokenKind::FormatEnd)
                {
                    hole.ends_expression = true;
                }
                continue;
            };
            if token.kind == TokenKind::RightBrace && hole.braces == 0 {
                tokens.push(Token {
                    kind: TokenKind::FormatClose,
                    ..token
                });
                return true;
            }
            if token.kind == TokenKind::Colon && hole.top() {
                return self.format_spec(tokens, opening, token_start, diagnostic_start);
            }
            hole.token(token.kind);
            tokens.push(token);
        }
        self.recover_hole(tokens, opening, token_start, diagnostic_start);
        false
    }

    fn format_spec(
        &mut self,
        tokens: &mut Vec<Token>,
        opening: usize,
        token_start: usize,
        diagnostic_start: usize,
    ) -> bool {
        let start = self.offset;
        let mut nested = 0usize;
        while let Some(byte) = self.peek() {
            match byte {
                b'}' if nested == 0 => {
                    self.format_spec_token(tokens, start);
                    let brace = self.offset;
                    self.offset += 1;
                    tokens.push(Token {
                        kind: TokenKind::FormatClose,
                        span: self.span(brace),
                    });
                    return true;
                }
                b'{' => nested += 1,
                b'}' => nested -= 1,
                b'"' | b'\n' | b'\r' => break,
                _ => {}
            }
            self.offset += self.text[self.offset..]
                .chars()
                .next()
                .expect("format spec text")
                .len_utf8();
        }
        self.recover_hole(tokens, opening, token_start, diagnostic_start);
        false
    }

    fn format_spec_token(&mut self, tokens: &mut Vec<Token>, start: usize) {
        use crate::syntax::format::Spec;
        let span = self.span(start);
        let raw = &self.text[start..self.offset];
        let spec = match Spec::parse(raw) {
            Ok(spec) => spec,
            Err(error) => {
                let begin = span.start + error.offset as u32;
                let end = raw[error.offset..]
                    .chars()
                    .next()
                    .map_or(begin, |ch| begin + ch.len_utf8() as u32);
                self.diagnostics.push(
                    Diagnostic::error(
                        "E-FORMAT-SPEC",
                        error.message,
                        Span::new(self.file, begin, end),
                    )
                    .primary_label("invalid format specification"),
                );
                Spec::default()
            }
        };
        tokens.push(Token {
            kind: TokenKind::FormatSpec(spec),
            span,
        });
    }

    fn recover_hole(
        &mut self,
        tokens: &mut Vec<Token>,
        opening: usize,
        token_start: usize,
        diagnostic_start: usize,
    ) {
        // This lexical unit never formed an interpolation. Roll back its
        // speculative strings/tokens; preserve diagnostics from earlier units.
        tokens.truncate(token_start);
        let nested_failure = self.diagnostics[diagnostic_start..]
            .iter()
            .any(|diagnostic| diagnostic.code.starts_with("E-FORMAT-"));
        if nested_failure {
            // A nested format already supplied the cause (including its work
            // limit). Do not erase that cause or relabel it as an outer brace.
            if self.peek() == Some(b'"') {
                self.offset += 1;
            }
            self.format_end(tokens, self.offset);
            return;
        }
        self.diagnostics.truncate(diagnostic_start);
        let terminal = self.offset;
        if self.peek() == Some(b'"') {
            self.offset += 1;
        }
        let span = Span::new(self.file, opening as u32, opening as u32 + 1);
        let end = Span::new(self.file, terminal as u32, self.offset as u32);
        self.diagnostics.push(
            Diagnostic::error(
                "E-FORMAT-DELIMITER",
                "expected } to close this interpolation",
                span,
            )
            .primary_label("this interpolation has no closing brace")
            .label(
                end,
                "the format string ends before the interpolation is closed",
            )
            .help("insert } before the closing quote"),
        );
        self.format_end(tokens, terminal);
    }

    fn format_end(&self, tokens: &mut Vec<Token>, start: usize) {
        tokens.push(Token {
            kind: TokenKind::FormatEnd,
            span: self.span(start),
        });
    }

    fn text_token(&self, tokens: &mut Vec<Token>, start: usize) {
        if self.offset != start {
            tokens.push(Token {
                kind: TokenKind::FormatText,
                span: self.span(start),
            });
        }
    }
}
