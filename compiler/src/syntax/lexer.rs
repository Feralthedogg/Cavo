mod format;
use super::token::{Keyword, Token, TokenKind};
use crate::{
    diagnostic::Diagnostic,
    source::{FileId, SourceFile, Span},
    symbol::Interner,
};

pub fn lex(
    source: &SourceFile,
    symbols: &mut Interner,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<Token> {
    lex_text(source.id, source.text(), symbols, diagnostics)
}

pub(crate) fn lex_text(
    file: FileId,
    text: &str,
    symbols: &mut Interner,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<Token> {
    debug_assert!(u32::try_from(text.len()).is_ok());
    Lexer {
        file,
        text,
        symbols,
        diagnostics,
        offset: 0,
        formats: 0,
    }
    .run()
}

struct Lexer<'a> {
    file: FileId,
    text: &'a str,
    symbols: &'a mut Interner,
    diagnostics: &'a mut Vec<Diagnostic>,
    offset: usize,
    formats: usize,
}

impl Lexer<'_> {
    fn run(mut self) -> Vec<Token> {
        let mut tokens = Vec::new();
        while self.offset < self.text.len() {
            if let Some(token) = self.next_token(&mut tokens) {
                tokens.push(token);
            }
        }
        let end = self.offset as u32;
        tokens.push(Token {
            kind: TokenKind::Eof,
            span: Span::new(self.file, end, end),
        });
        tokens
    }

    fn next_token(&mut self, tokens: &mut Vec<Token>) -> Option<Token> {
        self.trivia();
        if self.offset == self.text.len() {
            return None;
        }
        if self.bytes()[self.offset..].starts_with(b"f\"") {
            self.format_string(tokens);
            return None;
        }
        let start = self.offset;
        let byte = self.bytes()[self.offset];
        let kind = if let Some(kind) = self.quoted_token(start) {
            kind
        } else if byte.is_ascii_alphabetic() || byte == b'_' {
            self.offset += 1;
            while self.peek().is_some_and(is_ident_continue) {
                self.offset += 1;
            }
            let word = &self.text[start..self.offset];
            if word == "_" {
                TokenKind::Underscore
            } else {
                // Retain a symbol for the unambiguous `.spawn` method name;
                // the lexical token remains a keyword in every other position.
                if word == "spawn" {
                    self.symbols.intern(word);
                }
                Keyword::from_text(word).map_or_else(
                    || TokenKind::Ident(self.symbols.intern(word)),
                    TokenKind::Keyword,
                )
            }
        } else if byte.is_ascii_digit() {
            self.number(start)
        } else if let Some((length, kind)) = self.punctuation() {
            self.offset += length;
            kind
        } else {
            let ch = self.text[self.offset..]
                .chars()
                .next()
                .expect("nonempty source tail");
            self.offset += ch.len_utf8();
            self.error(
                "E-LEX-001",
                format!("unexpected character {ch:?}; identifiers use ASCII"),
                start,
            );
            return None;
        };
        Some(Token {
            kind,
            span: self.span(start),
        })
    }

    fn quoted_token(&mut self, start: usize) -> Option<TokenKind> {
        Some(match self.bytes()[start..] {
            [b'b', delimiter @ (b'"' | b'\''), ..] => self.quoted_bytes(start, delimiter),
            [b'"', ..] => {
                self.quoted(start, b'"');
                TokenKind::String
            }
            [b'\'', ..] => self.apostrophe(start),
            _ => return None,
        })
    }

    fn quoted_bytes(&mut self, start: usize, delimiter: u8) -> TokenKind {
        self.offset += 2;
        let mut count = 0;
        let mut first = 0;
        while let Some(byte) = self.peek() {
            if byte == delimiter {
                self.offset += 1;
                if delimiter == b'"' {
                    return TokenKind::ByteString;
                }
                if count != 1 {
                    self.error(
                        "E-LEX-003",
                        "byte literal must contain exactly one byte",
                        start,
                    );
                }
                return TokenKind::Byte(first);
            }
            if matches!(byte, b'\n' | b'\r') {
                break;
            }
            let at = self.offset;
            let mut rest = &self.text[at..];
            let decoded = super::bytes::take(&mut rest);
            self.offset = self.text.len() - rest.len();
            match decoded {
                Ok(value) if count == 0 => first = value,
                Ok(_) => {}
                Err(message) => self.error("E-LEX-003", message, at),
            }
            count += 1;
        }
        self.error("E-LEX-003", "unterminated byte literal", start);
        if delimiter == b'"' {
            TokenKind::ByteString
        } else {
            TokenKind::Byte(first)
        }
    }

    fn bytes(&self) -> &[u8] {
        self.text.as_bytes()
    }
    fn peek(&self) -> Option<u8> {
        self.bytes().get(self.offset).copied()
    }
    fn span(&self, start: usize) -> Span {
        Span::new(self.file, start as u32, self.offset as u32)
    }

    fn error(&mut self, code: &'static str, message: impl Into<String>, start: usize) {
        crate::diagnostic::report(
            self.diagnostics,
            Diagnostic::error(code, message, self.span(start)),
        );
    }

    fn trivia(&mut self) {
        loop {
            while self.peek().is_some_and(|b| b.is_ascii_whitespace()) {
                self.offset += 1;
            }
            let tail = &self.bytes()[self.offset..];
            if tail.starts_with(b"//") {
                while self.peek().is_some_and(|b| !matches!(b, b'\r' | b'\n')) {
                    self.offset += 1;
                }
            } else if tail.starts_with(b"/*") {
                let start = self.offset;
                self.offset += 2;
                let mut depth = 1_usize;
                while self.offset < self.bytes().len() && depth > 0 {
                    let tail = &self.bytes()[self.offset..];
                    if tail.starts_with(b"/*") {
                        depth += 1;
                        self.offset += 2;
                    } else if tail.starts_with(b"*/") {
                        depth -= 1;
                        self.offset += 2;
                    } else {
                        self.offset += 1;
                    }
                }
                if depth != 0 {
                    self.error("E-LEX-002", "unterminated block comment", start);
                }
            } else {
                break;
            }
        }
    }

    fn number(&mut self, start: usize) -> TokenKind {
        let radix = self.numeric_radix(start);
        self.digit_run(radix, "numeric literal");
        let mut float = false;
        if radix == 10 {
            float |= self.decimal_fraction();
            float |= self.decimal_exponent();
        }
        let suffix = self.offset;
        while self.peek().is_some_and(is_ident_continue) {
            self.offset += 1;
        }
        let suffix = &self.text[suffix..self.offset];
        float |= suffix == "f32" || suffix == "f64";
        if radix != 10 && suffix.starts_with(|c: char| c.is_ascii_digit()) {
            self.error("E-LEX-004", "digit is invalid for this radix", start);
        }
        if float {
            TokenKind::Float
        } else {
            TokenKind::Integer
        }
    }

    fn numeric_radix(&mut self, start: usize) -> u32 {
        let radix = match self.bytes().get(start..start + 2) {
            Some(b"0x" | b"0X") => 16,
            Some(b"0b" | b"0B") => 2,
            Some(b"0o" | b"0O") => 8,
            _ => 10,
        };
        if radix != 10 {
            self.offset += 2;
        }
        radix
    }

    fn digit_run(&mut self, radix: u32, description: &str) {
        let start = self.offset;
        let mut has_digit = false;
        let mut previous_digit = false;
        let mut bad_separator = None;
        while let Some(byte) = self.peek() {
            if (byte as char).is_digit(radix) {
                has_digit = true;
                previous_digit = true;
            } else if byte == b'_' {
                let next_digit = self
                    .bytes()
                    .get(self.offset + 1)
                    .is_some_and(|byte| (*byte as char).is_digit(radix));
                if !previous_digit || !next_digit {
                    bad_separator.get_or_insert(self.offset);
                }
                previous_digit = false;
            } else {
                break;
            }
            self.offset += 1;
        }
        if !has_digit {
            self.error("E-LEX-004", format!("{description} requires digits"), start);
        } else if let Some(at) = bad_separator {
            self.error(
                "E-LEX-004",
                "numeric separators must occur singly between digits",
                at,
            );
        }
    }

    fn decimal_fraction(&mut self) -> bool {
        if self.peek() != Some(b'.')
            || !self
                .bytes()
                .get(self.offset + 1)
                .is_some_and(u8::is_ascii_digit)
        {
            return false;
        }
        self.offset += 1;
        self.digit_run(10, "fraction");
        true
    }

    fn decimal_exponent(&mut self) -> bool {
        if !matches!(self.peek(), Some(b'e' | b'E')) {
            return false;
        }
        self.offset += 1;
        if matches!(self.peek(), Some(b'+' | b'-')) {
            self.offset += 1;
        }
        self.digit_run(10, "exponent");
        true
    }

    fn apostrophe(&mut self, start: usize) -> TokenKind {
        self.offset += 1;
        if self
            .peek()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        {
            let name = self.offset;
            while self.peek().is_some_and(is_ident_continue) {
                self.offset += 1;
            }
            if self.peek() != Some(b'\'') {
                return TokenKind::Lifetime(self.symbols.intern(&self.text[name..self.offset]));
            }
        }
        self.offset = start;
        self.quoted(start, b'\'');
        TokenKind::Char
    }

    fn quoted(&mut self, start: usize, delimiter: u8) {
        self.offset += 1;
        let mut scalars = 0;
        while let Some(byte) = self.peek() {
            if byte == delimiter {
                self.offset += 1;
                if delimiter == b'\'' && scalars != 1 {
                    self.error(
                        "E-LEX-003",
                        "character literal must contain one Unicode scalar",
                        start,
                    );
                }
                return;
            }
            if matches!(byte, b'\n' | b'\r') {
                break;
            }
            scalars += 1;
            if byte == b'\\' {
                self.escape(start);
            } else {
                let ch = self.text[self.offset..]
                    .chars()
                    .next()
                    .expect("nonempty literal tail");
                self.offset += ch.len_utf8();
            }
        }
        self.error("E-LEX-003", "unterminated literal", start);
    }

    fn escape(&mut self, start: usize) {
        self.offset += 1;
        match self.peek() {
            Some(b'n' | b'r' | b't' | b'0' | b'\\' | b'\'' | b'"') => self.offset += 1,
            Some(b'x') => self.hex_escape(start),
            Some(b'u') => self.unicode_escape(start),
            Some(_) => {
                self.offset += self.text[self.offset..]
                    .chars()
                    .next()
                    .expect("escape tail")
                    .len_utf8();
                self.error("E-LEX-003", "unknown escape sequence", start);
            }
            None => {}
        }
    }

    fn hex_escape(&mut self, start: usize) {
        self.offset += 1;
        let mut value = 0;
        for _ in 0..2 {
            if let Some(digit) = self.peek().and_then(|b| (b as char).to_digit(16)) {
                value = value * 16 + digit;
                self.offset += 1;
            } else {
                self.error("E-LEX-003", "expected two hexadecimal escape digits", start);
                break;
            }
        }
        if value > 0x7f {
            self.error(
                "E-LEX-003",
                "hex escapes must be ASCII; use a Unicode escape",
                start,
            );
        }
    }

    fn unicode_escape(&mut self, start: usize) {
        self.offset += 1;
        if self.peek() != Some(b'{') {
            self.error("E-LEX-003", "expected '{' after Unicode escape", start);
            return;
        }
        self.offset += 1;
        let digits = self.offset;
        let mut value = Some(0_u32);
        while let Some(digit) = self.peek().and_then(|b| (b as char).to_digit(16)) {
            value = value.and_then(|n| n.checked_mul(16)?.checked_add(digit));
            self.offset += 1;
        }
        if self.peek() == Some(b'}') {
            self.offset += 1;
        } else {
            self.error("E-LEX-003", "unterminated Unicode escape", start);
        }
        if digits == self.offset - 1 || value.and_then(char::from_u32).is_none() {
            self.error("E-LEX-003", "invalid Unicode scalar escape", start);
        }
    }

    fn punctuation(&self) -> Option<(usize, TokenKind)> {
        use TokenKind::*;
        let tail = &self.bytes()[self.offset..];
        for (text, kind) in [
            ("<<=", ShiftLeftEqual),
            (">>=", ShiftRightEqual),
            ("...", Ellipsis),
            ("::", ColonColon),
            ("..", DotDot),
            ("->", Arrow),
            ("=>", FatArrow),
            ("<=", LessEqual),
            (">=", GreaterEqual),
            ("==", EqualEqual),
            ("!=", BangEqual),
            ("&&", AmpAmp),
            ("||", PipePipe),
            ("|>", PipeGreater),
            ("<<", ShiftLeft),
            (">>", ShiftRight),
            ("+=", PlusEqual),
            ("-=", MinusEqual),
            ("*=", StarEqual),
            ("/=", SlashEqual),
            ("%=", PercentEqual),
            ("&=", AmpEqual),
            ("|=", PipeEqual),
            ("^=", CaretEqual),
        ] {
            if tail.starts_with(text.as_bytes()) {
                return Some((text.len(), kind));
            }
        }
        let kind = match tail[0] {
            b'(' => LeftParen,
            b')' => RightParen,
            b'{' => LeftBrace,
            b'}' => RightBrace,
            b'[' => LeftBracket,
            b']' => RightBracket,
            b';' => Semicolon,
            b':' => Colon,
            b',' => Comma,
            b'.' => Dot,
            b'@' => At,
            b'+' => Plus,
            b'-' => Minus,
            b'*' => Star,
            b'/' => Slash,
            b'%' => Percent,
            b'&' => Amp,
            b'|' => Pipe,
            b'^' => Caret,
            b'!' => Bang,
            b'~' => Tilde,
            b'=' => Equal,
            b'<' => Less,
            b'>' => Greater,
            b'?' => Question,
            _ => return None,
        };
        Some((1, kind))
    }
}

fn is_ident_continue(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}
