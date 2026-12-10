use super::*;
use crate::{hir::BitRange, syntax::token::TokenKind};

impl Context<'_> {
    pub(super) fn bitfield(
        &mut self,
        definition: DefId,
        item: &ast::Item,
        declared: &[ast::Field],
        fields: &mut Vec<hir::Field>,
    ) -> Option<hir::Bitfield> {
        let mut attributes = item
            .attributes
            .iter()
            .filter(|a| self.symbols.get(a.name.symbol) == "bitfield");
        let Some(attribute) = attributes.next() else {
            for field in declared {
                if let Some(bits) = field
                    .attributes
                    .iter()
                    .find(|a| self.symbols.get(a.name.symbol) == "bits")
                {
                    self.error("E-BITFIELD", "@bits requires a bitfield struct", bits.span);
                }
            }
            return None;
        };
        if attributes.next().is_some()
            || self.definition(definition).kind != D::Record
            || !self
                .definition(definition)
                .generic_parameter_kinds
                .is_empty()
            || item
                .attributes
                .iter()
                .any(|a| matches!(self.symbols.get(a.name.symbol), "align" | "packed" | "repr"))
        {
            self.error(
                "E-BITFIELD",
                "@bitfield requires one concrete struct with its backing word's layout",
                attribute.span,
            );
            return None;
        }
        let (word, capacity) = self.bitfield_backing(attribute)?;
        let logical = self.bitfield_members(declared, fields, capacity)?;
        *fields = vec![hir::Field {
            name: self.definition(definition).name,
            ty: word,
            visibility: Visibility::Private,
            span: attribute.span,
        }];
        Some(hir::Bitfield { fields: logical })
    }

    fn bitfield_backing(&mut self, attribute: &ast::Attribute) -> Option<(TyId, u16)> {
        if let [token] = attribute.arguments.as_slice()
            && let TokenKind::Ident(name) = token.kind
            && let Some(ty) = self.program.types.builtin(self.symbols.get(name))
            && let Some(width) = unsigned_width(&self.program.types, ty)
        {
            return Some((ty, width));
        }
        self.error(
            "E-BITFIELD",
            "bitfield backing must be u8, u16, u32, u64, or u128",
            attribute.span,
        );
        None
    }

    fn bitfield_members(
        &mut self,
        declared: &[ast::Field],
        fields: &[hir::Field],
        capacity: u16,
    ) -> Option<Vec<(hir::Field, BitRange)>> {
        let mut offset = 0;
        let mut logical = Vec::new();
        for (field, checked) in declared.iter().zip(fields.iter()) {
            let width = self.bitfield_width(field, checked.ty);
            let Some(width) = width.filter(|width| offset + width <= capacity) else {
                if width.is_some() {
                    self.error(
                        "E-BITFIELD-WIDTH",
                        "bitfield fields exceed the backing word",
                        field.name.span,
                    );
                }
                continue;
            };
            logical.push((checked.clone(), BitRange { offset, width }));
            offset += width;
        }
        (logical.len() == fields.len()).then_some(logical)
    }

    fn bitfield_width(&mut self, field: &ast::Field, ty: TyId) -> Option<u16> {
        let mut widths = field
            .attributes
            .iter()
            .filter(|a| self.symbols.get(a.name.symbol) == "bits");
        let max = if ty == TyId::BOOL {
            Some(1)
        } else {
            unsigned_width(&self.program.types, ty)
        };
        let mut width = None;
        if let Some(a) = widths.next()
            && let [token] = a.arguments.as_slice()
            && token.kind == TokenKind::Integer
            && widths.next().is_none()
            && let Some((n, "")) =
                literal::integer_parts(self.sources.file(token.span.file).slice(token.span))
            && max.is_some_and(|max| (1..=u128::from(max)).contains(&n))
        {
            width = Some(n as u16);
        }
        if width.is_none() {
            self.error(
                "E-BITFIELD-WIDTH",
                "field needs one @bits width within its unsigned integer type or bool",
                field.name.span,
            );
        }
        width
    }
}

fn unsigned_width(types: &TypeContext, ty: TyId) -> Option<u16> {
    match *types.get(ty) {
        Ty::Integer {
            signed: false,
            bits,
        } if bits != 0 => Some(bits),
        _ => None,
    }
}
