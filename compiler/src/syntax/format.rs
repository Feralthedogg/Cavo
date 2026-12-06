//! Constant formatting options. No runtime expression is evaluated by this parser.

pub const MAX_WIDTH: u32 = 4096;
pub const MAX_PRECISION: u32 = 1024;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Alignment {
    #[default]
    Default,
    Left,
    Right,
    Center,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Sign {
    #[default]
    Minus,
    Plus,
    Space,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Kind {
    #[default]
    Default,
    Decimal,
    Hex,
    UpperHex,
    Binary,
    Octal,
    Fixed,
    UpperFixed,
    Exponent,
    UpperExponent,
    General,
    UpperGeneral,
    String,
    Debug,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Spec {
    pub fill: char,
    pub alignment: Alignment,
    pub sign: Sign,
    pub alternate: bool,
    pub zero: bool,
    pub width: u32,
    pub precision: Option<u32>,
    pub kind: Kind,
}

impl Default for Spec {
    fn default() -> Self {
        Self {
            fill: ' ',
            alignment: Alignment::Default,
            sign: Sign::Minus,
            alternate: false,
            zero: false,
            width: 0,
            precision: None,
            kind: Kind::Default,
        }
    }
}

#[derive(Debug)]
pub struct Error {
    pub message: &'static str,
    pub offset: usize,
}

pub enum ValueClass {
    Character,
    Text,
    Boolean,
    Integer,
    Float,
}

impl Spec {
    pub fn parse(text: &str) -> Result<Self, Error> {
        Parser {
            text,
            offset: 0,
            spec: Self::default(),
        }
        .run()
    }

    pub fn options(self) -> u64 {
        u64::from(self.alignment as u8)
            | (u64::from(self.sign as u8) << 2)
            | (u64::from(self.alternate) << 4)
            | (u64::from(self.zero) << 5)
            | (u64::from(self.kind as u8) << 8)
    }

    pub fn accepts(self, value: ValueClass) -> Result<(), &'static str> {
        let valid = match value {
            ValueClass::Character => {
                matches!(self.kind, Kind::Default | Kind::String | Kind::Debug)
                    && (self.kind != Kind::Debug || self.precision.is_none())
                    && self.sign == Sign::Minus
                    && !self.alternate
                    && !self.zero
            }
            ValueClass::Text | ValueClass::Boolean => {
                matches!(self.kind, Kind::Default | Kind::String)
                    && self.sign == Sign::Minus
                    && !self.alternate
                    && !self.zero
            }
            ValueClass::Integer => {
                self.precision.is_none()
                    && matches!(
                        self.kind,
                        Kind::Default
                            | Kind::Decimal
                            | Kind::Hex
                            | Kind::UpperHex
                            | Kind::Binary
                            | Kind::Octal
                    )
            }
            ValueClass::Float => matches!(
                self.kind,
                Kind::Default
                    | Kind::Fixed
                    | Kind::UpperFixed
                    | Kind::Exponent
                    | Kind::UpperExponent
                    | Kind::General
                    | Kind::UpperGeneral
            ),
        };
        if !valid {
            return Err("these formatting options do not apply to this value's type");
        }
        if self.zero && self.alignment != Alignment::Default {
            return Err(
                "zero padding cannot be combined with explicit alignment; use a zero fill character instead",
            );
        }
        Ok(())
    }
}

struct Parser<'a> {
    text: &'a str,
    offset: usize,
    spec: Spec,
}
impl Parser<'_> {
    fn peek(&self) -> Option<char> {
        self.text[self.offset..].chars().next()
    }
    fn take(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.offset += ch.len_utf8();
        Some(ch)
    }
    fn error(&self, message: &'static str) -> Error {
        Error {
            message,
            offset: self.offset,
        }
    }

    fn run(mut self) -> Result<Spec, Error> {
        self.alignment()?;
        self.spec.sign = match self.peek() {
            Some('+') => {
                self.take();
                Sign::Plus
            }
            Some(' ') => {
                self.take();
                Sign::Space
            }
            Some('-') => {
                self.take();
                Sign::Minus
            }
            _ => Sign::Minus,
        };
        if self.peek() == Some('#') {
            self.take();
            self.spec.alternate = true;
        }
        if self.peek() == Some('0') {
            self.take();
            self.spec.zero = true;
        }
        self.spec.width = self.number(MAX_WIDTH)?.unwrap_or(0);
        if self.peek() == Some('.') {
            self.take();
            self.spec.precision = Some(
                self.number(MAX_PRECISION)?
                    .ok_or_else(|| self.error("expected a decimal precision after ."))?,
            );
        }
        self.spec.kind = self.kind()?;
        if self.peek().is_some() {
            return Err(self.error("unexpected text in format specification"));
        }
        if self.spec.kind == Kind::Debug
            && self.spec
                != (Spec {
                    kind: Kind::Debug,
                    ..Spec::default()
                })
        {
            return Err(self.error(
                "Debug formatting currently supports only :? without width, precision or flags",
            ));
        }
        Ok(self.spec)
    }

    fn alignment(&mut self) -> Result<(), Error> {
        let mut chars = self.text.chars();
        let first = chars.next();
        let alignment = |ch| match ch {
            '<' => Some(Alignment::Left),
            '>' => Some(Alignment::Right),
            '^' => Some(Alignment::Center),
            _ => None,
        };
        if let Some(value) = chars.next().and_then(alignment) {
            let fill = first.expect("a second character requires a first");
            if fill.is_control() || matches!(fill, '{' | '}' | '"' | '\\') {
                return Err(self.error("invalid format fill character"));
            }
            self.spec.fill = fill;
            self.spec.alignment = value;
            self.take();
            self.take();
        } else if let Some(value) = first.and_then(alignment) {
            self.spec.alignment = value;
            self.take();
        }
        Ok(())
    }

    fn number(&mut self, limit: u32) -> Result<Option<u32>, Error> {
        let mut value = None;
        while let Some(digit) = self
            .peek()
            .filter(char::is_ascii_digit)
            .and_then(|ch| ch.to_digit(10))
        {
            let next = value
                .unwrap_or(0u32)
                .checked_mul(10)
                .and_then(|n| n.checked_add(digit));
            if next.is_none_or(|n| n > limit) {
                return Err(self.error("format width or precision exceeds its supported limit"));
            }
            value = next;
            self.take();
        }
        Ok(value)
    }

    fn kind(&mut self) -> Result<Kind, Error> {
        Ok(match self.peek() {
            None => Kind::Default,
            Some(ch) => {
                let kind = match ch {
                    'd' => Kind::Decimal,
                    'x' => Kind::Hex,
                    'X' => Kind::UpperHex,
                    'b' => Kind::Binary,
                    'o' => Kind::Octal,
                    'f' => Kind::Fixed,
                    'F' => Kind::UpperFixed,
                    'e' => Kind::Exponent,
                    'E' => Kind::UpperExponent,
                    'g' => Kind::General,
                    'G' => Kind::UpperGeneral,
                    's' => Kind::String,
                    '{' => return Err(self.error("dynamic format width or precision is not supported; use a constant specification")),
                    '?' => Kind::Debug,
                    _ => return Err(self.error("unknown format presentation type; use d, x, X, b, o, f, F, e, E, g, G or s")),
                };
                self.take();
                kind
            }
        })
    }
}
