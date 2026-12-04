use crate::{
    external::interface::qualified,
    hir,
    symbol::Interner,
    types::{GenericArg, Ty},
};
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Scalar(u8);

const NAMES: [&str; 16] = [
    "bool", "char", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128",
    "usize", "f32", "f64",
];

impl Scalar {
    pub fn named(name: &str) -> Option<Self> {
        NAMES
            .iter()
            .position(|&entry| entry == name)
            .map(|index| Self(index as u8))
    }

    pub fn decode(byte: u8) -> Option<Self> {
        NAMES.get(byte as usize).map(|_| Self(byte))
    }

    pub fn byte(self) -> u8 {
        self.0
    }

    pub fn name(self) -> &'static str {
        NAMES[self.0 as usize]
    }

    pub fn of(ty: &Ty) -> Option<Self> {
        match ty {
            Ty::Bool => Self::named("bool"),
            Ty::Char => Self::named("char"),
            Ty::Integer { signed, bits } => {
                let ordinal = match *bits {
                    8 => 0,
                    16 => 1,
                    32 => 2,
                    64 => 3,
                    128 => 4,
                    0 => 5,
                    _ => return None,
                };
                Some(Self(if *signed { 2 } else { 8 } + ordinal))
            }
            Ty::Float { bits: 32 } => Self::named("f32"),
            Ty::Float { bits: 64 } => Self::named("f64"),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Request {
    pub template: String,
    pub arguments: Vec<Scalar>,
}

impl Request {
    pub fn from_instance(
        program: &hir::Program,
        symbols: &Interner,
        key: &super::InstanceKey,
    ) -> Option<Self> {
        let arguments = key
            .arguments
            .iter()
            .map(|&argument| {
                let GenericArg::Type(ty) = argument else {
                    return None;
                };
                Scalar::of(program.types.get(ty))
            })
            .collect::<Option<_>>()?;
        Some(Self {
            template: qualified(program, symbols, key.definition),
            arguments,
        })
    }

    pub fn symbol(&self) -> String {
        let fields: Vec<_> = std::iter::once(self.template.as_bytes())
            .chain(
                self.arguments
                    .iter()
                    .map(|argument| argument.name().as_bytes()),
            )
            .collect();
        let digest =
            crate::build_cache::compiler_identity("cavo.native.generic-symbol.v1", &fields)
                .to_string();
        format!("__cavo_inst_{}", &digest[7..39])
    }
}

impl fmt::Display for Request {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}<", self.template)?;
        for (index, value) in self.arguments.iter().enumerate() {
            if index != 0 {
                f.write_str(",")?;
            }
            f.write_str(value.name())?;
        }
        f.write_str(">")
    }
}
