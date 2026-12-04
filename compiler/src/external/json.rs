//! Small bounded JSON reader for summary documents. Duplicate members are errors.
use std::collections::BTreeMap;

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Json {
    Null,
    Bool(bool),
    Number(u64),
    OtherNumber(String),
    String(String),
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>),
}
pub(super) fn parse(text: &str) -> Result<Json, String> {
    parse_bounded(text, 262_144, 4096)
}

pub(crate) fn parse_bounded(text: &str, bytes: usize, nodes: usize) -> Result<Json, String> {
    parse_with_numbers(text, bytes, nodes, false)
}

pub(crate) fn parse_rpc(text: &str, bytes: usize, nodes: usize) -> Result<Json, String> {
    parse_with_numbers(text, bytes, nodes, true)
}

fn parse_with_numbers(
    text: &str,
    bytes: usize,
    nodes: usize,
    other_numbers: bool,
) -> Result<Json, String> {
    if text.len() > bytes {
        return Err("JSON document exceeds its byte limit".into());
    }
    let mut parser = Parser {
        text,
        at: 0,
        nodes,
        other_numbers,
    };
    let value = parser.value(0)?;
    parser.space();
    if parser.at != text.len() {
        return Err(parser.error("trailing content"));
    }
    Ok(value)
}

pub(crate) fn quote(text: &str) -> String {
    use std::fmt::Write;
    let mut output = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => output.push_str("\\\""),
            '\\' => output.push_str("\\\\"),
            '\n' => output.push_str("\\n"),
            '\r' => output.push_str("\\r"),
            '\t' => output.push_str("\\t"),
            ch if ch < ' ' => {
                let _ = write!(output, "\\u{:04x}", ch as u32);
            }
            ch => output.push(ch),
        }
    }
    output.push('"');
    output
}
struct Parser<'a> {
    text: &'a str,
    at: usize,
    nodes: usize,
    other_numbers: bool,
}
impl Parser<'_> {
    fn error(&self, message: &str) -> String {
        format!("{message} at byte {}", self.at)
    }
    fn space(&mut self) {
        while self
            .text
            .as_bytes()
            .get(self.at)
            .is_some_and(|b| matches!(b, b' ' | b'\n' | b'\r' | b'\t'))
        {
            self.at += 1;
        }
    }
    fn eat(&mut self, byte: u8) -> bool {
        self.space();
        if self.text.as_bytes().get(self.at) == Some(&byte) {
            self.at += 1;
            true
        } else {
            false
        }
    }
    fn require(&mut self, byte: u8) -> Result<(), String> {
        if self.eat(byte) {
            Ok(())
        } else {
            Err(self.error("unexpected JSON token"))
        }
    }
    fn value(&mut self, depth: usize) -> Result<Json, String> {
        if depth > 32 || self.nodes == 0 {
            return Err(self.error("JSON resource limit exceeded"));
        }
        self.nodes -= 1;
        self.space();
        match self.text.as_bytes().get(self.at) {
            Some(b'"') => Ok(Json::String(self.string()?)),
            Some(b'{') => {
                self.at += 1;
                let mut members = BTreeMap::new();
                if !self.eat(b'}') {
                    loop {
                        let name = self.string()?;
                        self.require(b':')?;
                        let value = self.value(depth + 1)?;
                        if members.insert(name, value).is_some() {
                            return Err(self.error("duplicate JSON member"));
                        }
                        if self.eat(b'}') {
                            break;
                        }
                        self.require(b',')?;
                    }
                }
                Ok(Json::Object(members))
            }
            Some(b'[') => {
                self.at += 1;
                let mut items = Vec::new();
                if !self.eat(b']') {
                    loop {
                        items.push(self.value(depth + 1)?);
                        if self.eat(b']') {
                            break;
                        }
                        self.require(b',')?;
                    }
                }
                Ok(Json::Array(items))
            }
            Some(b'-' | b'0'..=b'9') if self.other_numbers => self.rpc_number(),
            Some(b'0'..=b'9') => {
                let start = self.at;
                self.at += 1;
                if self.text.as_bytes()[start] != b'0' {
                    while self
                        .text
                        .as_bytes()
                        .get(self.at)
                        .is_some_and(u8::is_ascii_digit)
                    {
                        self.at += 1;
                    }
                }
                self.text[start..self.at]
                    .parse()
                    .map(Json::Number)
                    .map_err(|_| self.error("integer overflow"))
            }
            _ => {
                for (word, value) in [
                    ("true", Json::Bool(true)),
                    ("false", Json::Bool(false)),
                    ("null", Json::Null),
                ] {
                    if self.text[self.at..].starts_with(word) {
                        self.at += word.len();
                        return Ok(value);
                    }
                }
                Err(self.error("expected JSON value"))
            }
        }
    }
    fn rpc_number(&mut self) -> Result<Json, String> {
        let start = self.at;
        self.at += usize::from(self.text.as_bytes()[self.at] == b'-');
        if self.text.as_bytes().get(self.at) == Some(&b'0') {
            self.at += 1;
        } else {
            self.digits()?;
        }
        if self.text.as_bytes().get(self.at) == Some(&b'.') {
            self.at += 1;
            self.digits()?;
        }
        if matches!(self.text.as_bytes().get(self.at), Some(b'e' | b'E')) {
            self.at += 1;
            if matches!(self.text.as_bytes().get(self.at), Some(b'+' | b'-')) {
                self.at += 1;
            }
            self.digits()?;
        }
        let written = &self.text[start..self.at];
        Ok(written
            .parse()
            .map_or_else(|_| Json::OtherNumber(written.into()), Json::Number))
    }

    fn digits(&mut self) -> Result<(), String> {
        let count = self.text.as_bytes()[self.at..]
            .iter()
            .take_while(|byte| byte.is_ascii_digit())
            .count();
        if count == 0 {
            return Err(self.error("expected decimal digits"));
        }
        self.at += count;
        Ok(())
    }

    fn hex4(&mut self) -> Result<u16, String> {
        let bytes = self.text.as_bytes();
        let mut value = 0;
        for _ in 0..4 {
            let digit = match bytes.get(self.at) {
                Some(b'0'..=b'9') => bytes[self.at] - b'0',
                Some(b'a'..=b'f') => bytes[self.at] - b'a' + 10,
                Some(b'A'..=b'F') => bytes[self.at] - b'A' + 10,
                _ => return Err(self.error("invalid Unicode escape")),
            };
            value = value * 16 + u16::from(digit);
            self.at += 1;
        }
        Ok(value)
    }
    fn string(&mut self) -> Result<String, String> {
        self.require(b'"')?;
        let mut result = String::new();
        loop {
            let Some(ch) = self.text[self.at..].chars().next() else {
                return Err(self.error("unterminated string"));
            };
            self.at += ch.len_utf8();
            match ch {
                '"' => return Ok(result),
                '\\' => {
                    let Some(byte) = self.text.as_bytes().get(self.at).copied() else {
                        return Err(self.error("unfinished escape"));
                    };
                    self.at += 1;
                    result.push(match byte {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let first = self.hex4()?;
                            let code = if (0xd800..=0xdbff).contains(&first) {
                                if !self.text[self.at..].starts_with("\\u") {
                                    return Err(self.error("missing low surrogate"));
                                }
                                self.at += 2;
                                let second = self.hex4()?;
                                if !(0xdc00..=0xdfff).contains(&second) {
                                    return Err(self.error("invalid low surrogate"));
                                }
                                0x10000
                                    + ((u32::from(first) - 0xd800) << 10)
                                    + (u32::from(second) - 0xdc00)
                            } else {
                                u32::from(first)
                            };
                            char::from_u32(code)
                                .ok_or_else(|| self.error("invalid Unicode scalar"))?
                        }
                        _ => return Err(self.error("invalid escape")),
                    });
                }
                ch if ch < ' ' => return Err(self.error("unescaped control character")),
                ch => result.push(ch),
            }
        }
    }
}
