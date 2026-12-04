//! Independent host-formatting oracle. It uses Rust's numeric formatter rather
//! than the runtime's decimal multiplication and rounding-interval search.
use super::*;
use cavo_compiler::syntax::format::{Alignment, Kind, Sign, Spec, ValueClass};

struct Core {
    bytes: Vec<u8>,
    length: u64,
    characters: u64,
    prefix: u64,
    textual: bool,
}

impl Machine<'_> {
    pub(super) fn prepare_format(&mut self, arguments: &[Value], result: TyId) -> Result<Value> {
        let output = self.reference_target(&arguments[3])?;
        let empty = self.format_plan(output.ty, [0; 7])?;
        self.write(&output, &empty)?;
        let scratch = self.reference_target(&arguments[2])?;
        if self.length(&scratch)? < 1536 {
            return Ok(Value::integer(result, 1));
        }
        let source = self.reference_target(&arguments[0])?;
        let source = self.read(&source)?;
        let (kind, payload) = self.format_variant(&source)?;
        let style = self.reference_target(&arguments[1])?;
        let style = self.read(&style)?;
        let Some(spec) = decode_spec(&style) else {
            return Ok(Value::integer(result, 1));
        };
        let class = match kind {
            0 => ValueClass::Text,
            1 | 2 => ValueClass::Integer,
            3 => ValueClass::Boolean,
            6 => ValueClass::Character,
            _ => ValueClass::Float,
        };
        if spec.accepts(class).is_err() {
            return Ok(Value::integer(result, 1));
        }
        let core = self.format_core(kind, payload, spec)?;
        let fill = spec.fill.to_string().into_bytes();
        let Some(words) = layout(&core, spec, fill.len() as u64) else {
            return Ok(Value::integer(result, 1));
        };
        for index in 0..64 {
            let pointer = self.memory.offset(&scratch.pointer, index)?;
            self.write_word(&pointer, 1, fill[index as usize % fill.len()].into())?;
        }
        for (index, byte) in core.bytes.into_iter().enumerate() {
            if index + 64 >= 1536 {
                return Err(Error::Undefined("format oracle scratch bound"));
            }
            let pointer = self.memory.offset(&scratch.pointer, index as u64 + 64)?;
            self.write_word(&pointer, 1, byte.into())?;
        }
        let plan = self.format_plan(output.ty, words)?;
        self.write(&output, &plan)?;
        Ok(Value::integer(result, 0))
    }

    fn format_plan(&self, ty: TyId, words: [u64; 7]) -> Result<Value> {
        let layout::Kind::Record { fields, .. } = &self.layout(ty)?.kind else {
            return Err(Error::Undefined("format plan record"));
        };
        if fields.len() != 7 {
            return Err(Error::Undefined("format plan fields"));
        }
        Ok(Value {
            ty,
            kind: ValueKind::Fields(
                fields
                    .iter()
                    .zip(words)
                    .map(|(field, word)| Value::bits(field.ty, word.into()))
                    .collect(),
            ),
        })
    }

    fn format_variant<'a>(&self, value: &'a Value) -> Result<(usize, &'a Value)> {
        let ValueKind::Variant(variant, fields) = &value.kind else {
            return Err(Error::Undefined("format value variant"));
        };
        let index = self
            .program
            .hir
            .enums
            .iter()
            .find_map(|item| item.variants.iter().position(|id| id == variant))
            .ok_or(Error::Undefined("format variant identity"))?;
        let [payload] = fields.as_slice() else {
            return Err(Error::Undefined("format variant payload"));
        };
        Ok((index, payload))
    }

    fn format_core(&mut self, kind: usize, value: &Value, spec: Spec) -> Result<Core> {
        if kind == 0 {
            return self.format_text(value, spec);
        }
        let (body, prefix) = match kind {
            1 | 2 => integer(value.unsigned()?, kind == 1, spec),
            3 => {
                let word = if value.boolean_value()? {
                    "true"
                } else {
                    "false"
                };
                let count = spec.precision.unwrap_or(word.len() as u32) as usize;
                (word.chars().take(count).collect(), 0)
            }
            4 | 5 => {
                let ValueKind::FloatBits(bits) = value.kind else {
                    return Err(Error::Undefined("format float bits"));
                };
                float(bits, kind == 4, spec)
            }
            6 => {
                let scalar = u32::try_from(value.unsigned()?)
                    .ok()
                    .and_then(char::from_u32)
                    .ok_or(Error::Undefined("invalid format character"))?;
                (format_character(scalar, spec), 0)
            }
            _ => return Err(Error::Undefined("format primitive kind")),
        };
        Ok(Core {
            length: body.len() as u64,
            characters: body.chars().count() as u64,
            prefix,
            bytes: body.into_bytes(),
            textual: kind == 3 || kind == 6,
        })
    }

    fn format_text(&mut self, value: &Value, spec: Spec) -> Result<Core> {
        let address = self.reference_target(value)?;
        let length = self.length(&address)?;
        let limit = u64::from(spec.precision.unwrap_or(spec.width));
        let mut count = 0;
        let mut offset = 0;
        while offset < length && count < limit {
            self.tick()?;
            let mut bytes = [0u8; 4];
            let first = self.memory.offset(&address.pointer, offset)?;
            bytes[0] = self.read_word(&first, 1)? as u8;
            let width = match bytes[0] {
                0..=0x7f => 1,
                0xc2..=0xdf => 2,
                0xe0..=0xef => 3,
                0xf0..=0xf4 => 4,
                _ => return Err(Error::Undefined("invalid format UTF-8")),
            };
            if offset + width as u64 > length {
                return Err(Error::Undefined("format UTF-8 extent"));
            }
            for (index, byte) in bytes.iter_mut().enumerate().take(width).skip(1) {
                let pointer = self
                    .memory
                    .offset(&address.pointer, offset + index as u64)?;
                *byte = self.read_word(&pointer, 1)? as u8;
            }
            std::str::from_utf8(&bytes[..width])
                .map_err(|_| Error::Undefined("format UTF-8 scalar"))?;
            offset += width as u64;
            count += 1;
        }
        Ok(Core {
            bytes: Vec::new(),
            length: if spec.precision.is_some() {
                offset
            } else {
                length
            },
            characters: count,
            prefix: 0,
            textual: true,
        })
    }
}

fn decode_spec(value: &Value) -> Option<Spec> {
    let fields = value.fields().ok()?;
    let [options, fill, width, precision] = fields else {
        return None;
    };
    let bits = u64::try_from(options.unsigned().ok()?).ok()?;
    if bits & !0x0f3f != 0 {
        return None;
    }
    let fill = char::from_u32(u32::try_from(fill.unsigned().ok()?).ok()?)?;
    if fill.is_control() || matches!(fill, '{' | '}' | '"' | '\\') {
        return None;
    }
    let width = u32::try_from(width.unsigned().ok()?).ok()?;
    let precision = u32::try_from(precision.unsigned().ok()?).ok()?;
    if width > 4096 || precision > 1025 {
        return None;
    }
    let kind = match bits >> 8 {
        0 => Kind::Default,
        1 => Kind::Decimal,
        2 => Kind::Hex,
        3 => Kind::UpperHex,
        4 => Kind::Binary,
        5 => Kind::Octal,
        6 => Kind::Fixed,
        7 => Kind::UpperFixed,
        8 => Kind::Exponent,
        9 => Kind::UpperExponent,
        10 => Kind::General,
        11 => Kind::UpperGeneral,
        12 => Kind::String,
        13 => Kind::Debug,
        _ => return None,
    };
    let alignment = match bits & 3 {
        0 => Alignment::Default,
        1 => Alignment::Left,
        2 => Alignment::Right,
        _ => Alignment::Center,
    };
    let sign = match (bits >> 2) & 3 {
        0 => Sign::Minus,
        1 => Sign::Plus,
        2 => Sign::Space,
        _ => return None,
    };
    Some(Spec {
        fill,
        alignment,
        sign,
        alternate: bits & 16 != 0,
        zero: bits & 32 != 0,
        width,
        precision: precision.checked_sub(1),
        kind,
    })
}

fn format_character(value: char, spec: Spec) -> String {
    if spec.kind != Kind::Debug {
        return if spec.precision == Some(0) {
            String::new()
        } else {
            value.to_string()
        };
    }
    let escaped = match value {
        '\0' => "\\0".to_owned(),
        '\n' => "\\n".to_owned(),
        '\r' => "\\r".to_owned(),
        '\t' => "\\t".to_owned(),
        '\\' => "\\\\".to_owned(),
        '\'' => "\\'".to_owned(),
        c if u32::from(c) < 32 || c == '\u{7f}' => format!("\\x{:02x}", u32::from(c)),
        c => c.to_string(),
    };
    format!("'{escaped}'")
}

fn layout(core: &Core, spec: Spec, fill: u64) -> Option<[u64; 7]> {
    let count = u64::from(spec.width).saturating_sub(core.characters);
    let (before, zeros, after) = if spec.zero {
        (0, count, 0)
    } else {
        match spec.alignment {
            Alignment::Left => (0, 0, count),
            Alignment::Center => (count / 2, 0, count - count / 2),
            Alignment::Default if core.textual => (0, 0, count),
            _ => (count, 0, 0),
        }
    };
    let total = core
        .length
        .checked_add((before + after).checked_mul(fill)?.checked_add(zeros)?)?;
    Some([core.length, core.prefix, before, zeros, after, fill, total])
}

fn sign(negative: bool, policy: Sign) -> &'static str {
    if negative {
        "-"
    } else {
        match policy {
            Sign::Minus => "",
            Sign::Plus => "+",
            Sign::Space => " ",
        }
    }
}

fn integer(raw: u128, signed: bool, spec: Spec) -> (String, u64) {
    let negative = signed && raw >> 127 != 0;
    let magnitude = if negative {
        0u128.wrapping_sub(raw)
    } else {
        raw
    };
    let digits = match spec.kind {
        Kind::Hex => format!("{magnitude:x}"),
        Kind::UpperHex => format!("{magnitude:X}"),
        Kind::Binary => format!("{magnitude:b}"),
        Kind::Octal => format!("{magnitude:o}"),
        _ => magnitude.to_string(),
    };
    let radix = if spec.alternate {
        match spec.kind {
            Kind::Hex => "0x",
            Kind::UpperHex => "0X",
            Kind::Binary => "0b",
            Kind::Octal => "0o",
            _ => "",
        }
    } else {
        ""
    };
    let prefix = format!("{}{radix}", sign(negative, spec.sign));
    (format!("{prefix}{digits}"), prefix.len() as u64)
}

fn float(bits: u64, single: bool, spec: Spec) -> (String, u64) {
    let negative = bits >> if single { 31 } else { 63 } & 1 != 0;
    let value = if single {
        f64::from(f32::from_bits(bits as u32).abs())
    } else {
        f64::from_bits(bits).abs()
    };
    let prefix = sign(negative, spec.sign);
    let body = float_body(value, single, spec);
    (format!("{prefix}{body}"), prefix.len() as u64)
}

fn float_body(value: f64, single: bool, spec: Spec) -> String {
    let upper = matches!(
        spec.kind,
        Kind::UpperFixed | Kind::UpperExponent | Kind::UpperGeneral
    );
    if value.is_nan() {
        return if upper { "NAN" } else { "nan" }.into();
    }
    if value.is_infinite() {
        return if upper { "INF" } else { "inf" }.into();
    }
    let precision = spec.precision.unwrap_or(6) as usize;
    match spec.kind {
        Kind::Default if spec.precision.is_none() => {
            let raw = if single {
                (value as f32).to_string()
            } else {
                value.to_string()
            };
            let decimal = Decimal::parse(&raw);
            let exponent = decimal.point - 1;
            if exponent < -4 || exponent >= if single { 9 } else { 16 } {
                decimal.scientific(true, false)
            } else {
                decimal.fixed(true)
            }
        }
        Kind::Default | Kind::Fixed | Kind::UpperFixed => {
            let mut text = format!("{value:.precision$}");
            if spec.alternate && precision == 0 {
                text.push('.');
            }
            text
        }
        Kind::Exponent | Kind::UpperExponent => {
            let raw = format!("{value:.precision$e}");
            exponent_text(&raw, spec.alternate, upper)
        }
        _ => general(value, precision.max(1), spec.alternate, upper),
    }
}

fn exponent_text(raw: &str, alternate: bool, upper: bool) -> String {
    let (digits, power) = raw.split_once('e').unwrap();
    let power: i32 = power.parse().unwrap();
    let dot = if alternate && !digits.contains('.') {
        "."
    } else {
        ""
    };
    format!("{digits}{dot}{}{power:+03}", if upper { 'E' } else { 'e' })
}

fn general(value: f64, precision: usize, alternate: bool, upper: bool) -> String {
    let fraction = precision - 1;
    let raw = format!("{value:.fraction$e}");
    let mut decimal = Decimal::parse(&raw);
    if alternate {
        while decimal.digits.len() < precision {
            decimal.digits.push('0');
        }
    }
    let exponent = decimal.point - 1;
    if exponent < -4 || exponent >= precision as i32 {
        let mut text = decimal.scientific(false, upper);
        if alternate && precision == 1 {
            let index = text.find(['e', 'E']).unwrap();
            text.insert(index, '.');
        }
        text
    } else {
        let mut text = decimal.fixed(false);
        if alternate && !text.contains('.') {
            text.push('.');
        }
        text
    }
}

struct Decimal {
    digits: String,
    point: i32,
}
impl Decimal {
    fn parse(raw: &str) -> Self {
        let (mantissa, power) = raw
            .split_once(['e', 'E'])
            .map_or((raw, 0), |(a, b)| (a, b.parse::<i32>().unwrap()));
        let mut digits: String = mantissa.chars().filter(|ch| *ch != '.').collect();
        let before = mantissa.find('.').unwrap_or(mantissa.len());
        let leading = digits.bytes().take_while(|&byte| byte == b'0').count();
        if leading == digits.len() {
            return Self {
                digits: "0".into(),
                point: 1,
            };
        }
        digits.drain(..leading);
        while digits.len() > 1 && digits.ends_with('0') {
            digits.pop();
        }
        Self {
            digits,
            point: before as i32 + power - leading as i32,
        }
    }

    fn fixed(&self, float_marker: bool) -> String {
        let mut output = String::new();
        let whole = self.point.max(1) as usize;
        for i in 0..whole {
            output.push(if self.point > 0 {
                self.at(i as i32)
            } else {
                '0'
            });
        }
        let fraction =
            (self.digits.len() as i32 - self.point).max(i32::from(float_marker)) as usize;
        if fraction != 0 {
            output.push('.');
        }
        for i in 0..fraction {
            output.push(self.at(self.point + i as i32));
        }
        output
    }

    fn scientific(&self, float_marker: bool, upper: bool) -> String {
        let mut output = String::from(self.at(0));
        let fraction = (self.digits.len() - 1).max(usize::from(float_marker));
        if fraction != 0 {
            output.push('.');
        }
        for i in 0..fraction {
            output.push(self.at(i as i32 + 1));
        }
        format!(
            "{output}{}{:+03}",
            if upper { 'E' } else { 'e' },
            self.point - 1
        )
    }

    fn at(&self, index: i32) -> char {
        usize::try_from(index)
            .ok()
            .and_then(|index| self.digits.as_bytes().get(index))
            .map_or('0', |&byte| char::from(byte))
    }
}
