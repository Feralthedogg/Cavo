//! Concrete, public descriptors shared by native emission and MIR execution.
use crate::{
    hir::{Constant, DefinitionKind, Program},
    layout::{Kind, Table},
    symbol::Interner,
    syntax::ast::Visibility,
    types::{Ty, TyId},
};

const MAX_MEMBERS: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Query {
    TypeName,
    FieldCount,
    FieldName,
    FieldType,
    FieldByteOffset,
    FieldBitOffset,
    FieldBitWidth,
    VariantCount,
    VariantName,
    AttributeCount,
    AttributeName,
}

impl Query {
    pub(crate) fn named(name: &str) -> Option<Self> {
        Some(match name {
            "type_name" => Self::TypeName,
            "field_count" => Self::FieldCount,
            "field_name" => Self::FieldName,
            "field_type" => Self::FieldType,
            "field_byte_offset" => Self::FieldByteOffset,
            "field_bit_offset" => Self::FieldBitOffset,
            "field_bit_width" => Self::FieldBitWidth,
            "variant_count" => Self::VariantCount,
            "variant_name" => Self::VariantName,
            "attribute_count" => Self::AttributeCount,
            "attribute_name" => Self::AttributeName,
            _ => return None,
        })
    }

    pub(crate) fn text(self) -> bool {
        matches!(
            self,
            Self::TypeName
                | Self::FieldName
                | Self::FieldType
                | Self::VariantName
                | Self::AttributeName
        )
    }

    pub(crate) fn indexed(self) -> bool {
        !matches!(
            self,
            Self::TypeName | Self::FieldCount | Self::VariantCount | Self::AttributeCount
        )
    }

    pub(crate) fn needs_layout(self) -> bool {
        matches!(self, Self::FieldType | Self::FieldByteOffset)
    }

    pub(crate) fn missing(self) -> Constant {
        if self.text() {
            Constant::String(String::new())
        } else {
            number(0)
        }
    }

    pub(crate) fn describe(
        self,
        ty: TyId,
        program: &Program,
        layouts: &Table,
        symbols: &Interner,
    ) -> Result<Vec<Constant>, &'static str> {
        let shape = Descriptor {
            program,
            layouts,
            symbols,
        };
        let result = match self {
            Self::TypeName => vec![Constant::String(shape.type_name(ty)?)],
            Self::VariantCount | Self::VariantName => shape.variants(ty, self),
            Self::AttributeCount | Self::AttributeName => shape.attributes(ty, self),
            _ => shape.fields(ty, self)?,
        };
        if result.len() > MAX_MEMBERS {
            return Err("reflection descriptor exceeds the member limit");
        }
        Ok(result)
    }
}

struct Descriptor<'a> {
    program: &'a Program,
    layouts: &'a Table,
    symbols: &'a Interner,
}

impl Descriptor<'_> {
    fn nominal(&self, ty: TyId) -> Option<crate::hir::DefId> {
        match *self.program.types.get(ty) {
            Ty::Named { definition, .. }
            | Ty::Dynamic {
                trait_definition: definition,
                ..
            } => Some(definition),
            _ => None,
        }
    }

    fn type_name(&self, ty: TyId) -> Result<String, &'static str> {
        let name = match self.program.types.get(ty) {
            Ty::Bool | Ty::Char | Ty::Str | Ty::Integer { .. } | Ty::Float { .. } => self
                .program
                .types
                .display(ty, self.symbols, &self.program.definitions),
            Ty::Void => "()".into(),
            Ty::Named { definition, .. }
            | Ty::Dynamic {
                trait_definition: definition,
                ..
            } => self
                .symbols
                .get(self.program.definitions[definition].name)
                .into(),
            Ty::Reference { mutable: false, .. } => "&".into(),
            Ty::Reference { mutable: true, .. } => "&mut".into(),
            Ty::Pointer {
                constant: false, ..
            } => "ptr".into(),
            Ty::Pointer { constant: true, .. } => "ptr<const>".into(),
            Ty::Array { .. } | Ty::SymbolicArray { .. } => "array".into(),
            Ty::Slice(_) => "slice".into(),
            Ty::ForAll { .. } | Ty::Function { .. } => "fn".into(),
            _ => return Err("reflection requires a concrete checked type"),
        };
        Ok(name)
    }

    fn fields(&self, ty: TyId, query: Query) -> Result<Vec<Constant>, &'static str> {
        let record = self.nominal(ty).and_then(|definition| {
            self.program
                .records
                .iter()
                .find(|record| record.definition == definition)
        });
        let Some(record) = record else {
            return Ok(if query == Query::FieldCount {
                vec![number(0)]
            } else {
                Vec::new()
            });
        };
        let fields = record
            .source_fields()
            .enumerate()
            .filter(|(_, field)| field.visibility == Visibility::Public);
        if query == Query::FieldCount {
            return Ok(vec![number(fields.count() as u64)]);
        }
        fields
            .take(MAX_MEMBERS + 1)
            .map(|(index, field)| {
                let packed = record
                    .bitfield
                    .as_ref()
                    .map(|packed| packed.fields[index].1);
                let physical = self.layouts.get(ty).and_then(|layout| match &layout.kind {
                    Kind::Record { fields, .. } | Kind::Union { fields } => {
                        fields.get(if packed.is_some() { 0 } else { index })
                    }
                    _ => None,
                });
                match query {
                    Query::FieldName => Ok(Constant::String(self.symbols.get(field.name).into())),
                    Query::FieldType => Ok(Constant::String(
                        self.type_name(match packed {
                            Some(_) => field.ty,
                            None => {
                                physical
                                    .ok_or("field type requires a concrete record layout")?
                                    .ty
                            }
                        })?,
                    )),
                    Query::FieldByteOffset => Ok(number(
                        physical
                            .ok_or("field offset requires a concrete record layout")?
                            .offset,
                    )),
                    Query::FieldBitOffset => {
                        Ok(number(packed.map_or(0, |range| u64::from(range.offset))))
                    }
                    Query::FieldBitWidth => {
                        Ok(number(packed.map_or(0, |range| u64::from(range.width))))
                    }
                    _ => Err("invalid field reflection query"),
                }
            })
            .collect()
    }

    fn variants(&self, ty: TyId, query: Query) -> Vec<Constant> {
        let variants = self
            .nominal(ty)
            .and_then(|definition| {
                self.program
                    .enums
                    .iter()
                    .find(|item| item.definition == definition)
            })
            .map_or(&[][..], |item| &item.variants);
        if query == Query::VariantCount {
            return vec![number(variants.len() as u64)];
        }
        variants
            .iter()
            .take(MAX_MEMBERS + 1)
            .map(|id| Constant::String(self.symbols.get(self.program.definitions[id].name).into()))
            .collect()
    }

    fn attributes(&self, ty: TyId, query: Query) -> Vec<Constant> {
        let attributes = self
            .nominal(ty)
            .and_then(|definition| {
                let item = &self.program.definitions[definition];
                matches!(
                    item.kind,
                    DefinitionKind::Record
                        | DefinitionKind::Enum
                        | DefinitionKind::Union
                        | DefinitionKind::Trait
                )
                .then_some(item.attributes.as_slice())
            })
            .unwrap_or_default();
        if query == Query::AttributeCount {
            return vec![number(attributes.len() as u64)];
        }
        attributes
            .iter()
            .take(MAX_MEMBERS + 1)
            .map(|a| Constant::String(self.symbols.get(a.name).into()))
            .collect()
    }
}

fn number(value: u64) -> Constant {
    Constant::Integer {
        magnitude: u128::from(value),
        negative: false,
    }
}
