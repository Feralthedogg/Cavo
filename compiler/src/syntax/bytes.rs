//! ASCII source spelling for arbitrary byte data.

pub(crate) fn decode(text: &str) -> Option<Vec<u8>> {
    let mut rest = text.strip_prefix("b\"")?.strip_suffix('"')?;
    let mut output = Vec::with_capacity(rest.len());
    while !rest.is_empty() {
        output.push(take(&mut rest).ok()?);
    }
    Some(output)
}

/// Consumes one byte spelling. A malformed hex escape leaves the first
/// non-hex character for the lexer, including the closing quote.
pub(super) fn take(rest: &mut &str) -> Result<u8, &'static str> {
    let first = rest.chars().next().ok_or("expected a byte")?;
    *rest = &rest[first.len_utf8()..];
    if first != '\\' {
        return u8::try_from(first)
            .ok()
            .filter(u8::is_ascii)
            .ok_or("byte literals use ASCII source characters; use a hex escape");
    }
    escape(rest)
}

fn escape(rest: &mut &str) -> Result<u8, &'static str> {
    let ch = rest
        .chars()
        .next()
        .filter(|ch| !matches!(ch, '\n' | '\r'))
        .ok_or("unterminated byte escape")?;
    *rest = &rest[ch.len_utf8()..];
    Ok(match ch {
        '0' => 0,
        'n' => b'\n',
        'r' => b'\r',
        't' => b'\t',
        '\\' | '\'' | '"' => ch as u8,
        'x' => (hex(rest)? << 4) | hex(rest)?,
        'u' => return Err("Unicode escapes are unavailable in byte literals; use a hex escape"),
        _ => return Err("unknown byte escape sequence"),
    })
}

fn hex(rest: &mut &str) -> Result<u8, &'static str> {
    let digit = rest
        .chars()
        .next()
        .and_then(|ch| ch.to_digit(16))
        .ok_or("expected two hexadecimal escape digits")?;
    *rest = &rest[1..];
    Ok(digit as u8)
}
