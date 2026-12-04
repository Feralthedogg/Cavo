use super::{body::Emitter, *};

pub(super) const FORMAT_SCRATCH: u64 = 1536;
pub(super) const FORMAT_PAD: u64 = 64;

#[derive(Clone, Copy)]
pub(super) enum PartKind {
    Text,
    Signed,
    Unsigned,
    Boolean,
    Float32,
    Float64,
    Character,
}
impl PartKind {
    fn code(self) -> u32 {
        match self {
            Self::Text => 0,
            Self::Signed => 1,
            Self::Unsigned => 2,
            Self::Boolean => 3,
            Self::Float32 => 4,
            Self::Float64 => 5,
            Self::Character => 6,
        }
    }
}
pub(super) struct PartVariant {
    pub tag: u64,
    pub offset: u64,
    pub kind: PartKind,
}
pub(super) struct PieceShape {
    pub stride: u64,
    pub tag_bits: u16,
    pub variants: Vec<PartVariant>,
}
pub(super) struct SpecShape {
    pub stride: u64,
    pub offsets: [u64; 4],
}
pub(super) struct Render {
    pub data: String,
    pub scratch: String,
    pub plan: String,
    pub status: String,
}

impl Emitter<'_, '_> {
    pub(super) fn format_prepare(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (ty, value) = self.scalar(&arguments[0])?;
        let shape = self.format_piece_shape(self.format_referent(ty)?)?;
        let (ty, style) = self.scalar(&arguments[1])?;
        let style_shape = self.format_spec_shape(self.format_referent(ty)?)?;
        let spec = self.format_spec_descriptor(&style_shape, &style);
        let slot = self.string_slot(&arguments[2])?;
        let scratch = self.ir.temp(format!("load ptr, ptr {slot}, align 1"));
        let length_slot = self.ir.offset(&slot, 8);
        let capacity = self
            .ir
            .temp(format!("load i64, ptr {length_slot}, align 1"));
        let render = self.prepare_render(&shape, &value, &spec, &scratch, &capacity)?;
        let (ty, output) = self.scalar(&arguments[3])?;
        let layout = self.module.layout(self.format_referent(ty)?)?;
        let layout::Kind::Record { fields, .. } = &layout.kind else {
            return Err(self.error("format plan requires record storage"));
        };
        let fields = fields.clone();
        if fields.len() != 7 {
            return Err(self.error("format plan has the wrong field count"));
        }
        for (index, field) in fields.iter().enumerate() {
            let word = self.format_plan_word(&render.plan, index as u64);
            let target = self.ir.offset(&output, field.offset);
            self.store_scalar(&target, field.ty, &word)?;
        }
        let target = self.address(destination)?;
        self.store_scalar(&target.pointer, target.ty, &render.status)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn format_referent(&self, ty: TyId) -> Result<TyId, Error> {
        match self.module.program.hir.types.get(ty) {
            Ty::Reference { inner, .. } => Ok(*inner),
            _ => Err(self.error("format operation requires a reference")),
        }
    }

    pub(super) fn format_piece_shape(&self, ty: TyId) -> Result<PieceShape, Error> {
        let layout = self.module.layout(ty)?;
        let layout::Kind::Enum {
            tag_bytes,
            payload_offset,
            variants,
        } = &layout.kind
        else {
            return Err(self.error("format piece requires an enum"));
        };
        let mut result = Vec::with_capacity(variants.len());
        for variant in variants {
            let [field] = variant.fields.as_slice() else {
                return Err(self.error("format piece requires one payload"));
            };
            let kind = match self.module.program.hir.types.get(field.ty) {
                Ty::Reference {
                    mutable: false,
                    inner,
                    ..
                } if *inner == TyId::STR => PartKind::Text,
                Ty::Integer {
                    signed: true,
                    bits: 128,
                } => PartKind::Signed,
                Ty::Integer {
                    signed: false,
                    bits: 128,
                } => PartKind::Unsigned,
                Ty::Bool => PartKind::Boolean,
                Ty::Char => PartKind::Character,
                Ty::Float { bits: 32 } => PartKind::Float32,
                Ty::Float { bits: 64 } => PartKind::Float64,
                _ => return Err(self.error("unsupported format payload")),
            };
            result.push(PartVariant {
                tag: variant.discriminant,
                offset: payload_offset + field.offset,
                kind,
            });
        }
        Ok(PieceShape {
            stride: layout.size,
            tag_bits: u16::from(*tag_bytes) * 8,
            variants: result,
        })
    }

    pub(super) fn format_spec_shape(&self, ty: TyId) -> Result<SpecShape, Error> {
        let layout = self.module.layout(ty)?;
        let layout::Kind::Record { fields, .. } = &layout.kind else {
            return Err(self.error("format spec requires a record"));
        };
        let offsets: [u64; 4] = fields
            .iter()
            .map(|field| field.offset)
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| self.error("format spec requires four fields"))?;
        Ok(SpecShape {
            stride: layout.size,
            offsets,
        })
    }

    pub(super) fn format_spec_descriptor(&mut self, shape: &SpecShape, pointer: &str) -> String {
        let descriptor = self.ir.alloca(32, 8);
        for (index, (ty, offset)) in [("i64", 0), ("i32", 8), ("i64", 16), ("i64", 24)]
            .into_iter()
            .enumerate()
        {
            let field = self.ir.offset(pointer, shape.offsets[index]);
            let value = self.ir.temp(format!("load {ty}, ptr {field}, align 1"));
            let output = self.ir.offset(&descriptor, offset);
            self.ir
                .line(format!("store {ty} {value}, ptr {output}, align 1"));
        }
        descriptor
    }

    pub(super) fn format_default_spec(&mut self) -> String {
        let descriptor = self.ir.alloca(32, 8);
        for (ty, offset, value) in [
            ("i64", 0, 0),
            ("i32", 8, 32),
            ("i64", 16, 0),
            ("i64", 24, 0),
        ] {
            let output = self.ir.offset(&descriptor, offset);
            self.ir
                .line(format!("store {ty} {value}, ptr {output}, align 1"));
        }
        descriptor
    }

    pub(super) fn prepare_render(
        &mut self,
        shape: &PieceShape,
        pointer: &str,
        spec: &str,
        scratch: &str,
        capacity: &str,
    ) -> Result<Render, Error> {
        let value = self.format_value_descriptor(shape, pointer)?;
        let plan = self.ir.alloca(56, 8);
        self.module.runtime_import(
            "cavo_rt_format_prepare",
            "declare i32 @cavo_rt_format_prepare(ptr, ptr, ptr, i64, ptr)",
        )?;
        let status = self.ir.temp(format!("call i32 @cavo_rt_format_prepare(ptr {value}, ptr {spec}, ptr {scratch}, i64 {capacity}, ptr {plan})"));
        let tag_slot = self.ir.offset(&value, 32);
        let tag = self.ir.temp(format!("load i32, ptr {tag_slot}, align 1"));
        let textual = self.ir.temp(format!("icmp eq i32 {tag}, 0"));
        let data_slot = self.ir.offset(&value, 16);
        let text = self.ir.temp(format!("load ptr, ptr {data_slot}, align 1"));
        let scalar = self.ir.offset(scratch, FORMAT_PAD);
        let data = self
            .ir
            .temp(format!("select i1 {textual}, ptr {text}, ptr {scalar}"));
        Ok(Render {
            data,
            scratch: scratch.into(),
            plan,
            status,
        })
    }

    pub(super) fn format_plan_word(&mut self, plan: &str, index: u64) -> String {
        let field = self.ir.offset(plan, index * 8);
        self.ir.temp(format!("load i64, ptr {field}, align 1"))
    }

    fn format_value_descriptor(
        &mut self,
        shape: &PieceShape,
        pointer: &str,
    ) -> Result<String, Error> {
        let value = self.ir.alloca(40, 8);
        for offset in [0, 8, 24] {
            let slot = self.ir.offset(&value, offset);
            self.ir.line(format!("store i64 0, ptr {slot}, align 1"));
        }
        let slot = self.ir.offset(&value, 16);
        self.ir.line(format!("store ptr null, ptr {slot}, align 1"));
        let slot = self.ir.offset(&value, 32);
        self.ir.line(format!("store i32 -1, ptr {slot}, align 1"));
        let tag = self
            .ir
            .temp(format!("load i{}, ptr {pointer}, align 1", shape.tag_bits));
        let done = self.ir.fresh("format_value");
        let invalid = self.ir.fresh("format_invalid");
        let branches: Vec<_> = shape
            .variants
            .iter()
            .map(|_| self.ir.fresh("format_variant"))
            .collect();
        let cases = shape
            .variants
            .iter()
            .zip(&branches)
            .map(|(variant, label)| format!("i{} {}, label %{label}", shape.tag_bits, variant.tag))
            .collect::<Vec<_>>()
            .join(" ");
        self.ir.line(format!(
            "switch i{} {tag}, label %{invalid} [ {cases} ]",
            shape.tag_bits
        ));
        for (variant, label) in shape.variants.iter().zip(branches) {
            self.ir.start(&label);
            let payload = self.ir.offset(pointer, variant.offset);
            self.format_payload_descriptor(variant.kind, &payload, &value)?;
            self.ir.line(format!("br label %{done}"));
        }
        self.ir.start(&invalid);
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(value)
    }

    fn format_payload_descriptor(
        &mut self,
        kind: PartKind,
        payload: &str,
        output: &str,
    ) -> Result<(), Error> {
        let tag = self.ir.offset(output, 32);
        self.ir
            .line(format!("store i32 {}, ptr {tag}, align 1", kind.code()));
        match kind {
            PartKind::Text => {
                let data = self.ir.temp(format!("load ptr, ptr {payload}, align 1"));
                let input_length = self.ir.offset(payload, 8);
                let length = self
                    .ir
                    .temp(format!("load i64, ptr {input_length}, align 1"));
                let out_data = self.ir.offset(output, 16);
                let out_length = self.ir.offset(output, 24);
                self.ir
                    .line(format!("store ptr {data}, ptr {out_data}, align 1"));
                self.ir
                    .line(format!("store i64 {length}, ptr {out_length}, align 1"));
            }
            PartKind::Signed | PartKind::Unsigned => {
                let value = self.ir.temp(format!("load i128, ptr {payload}, align 1"));
                let low = self.ir.temp(format!("trunc i128 {value} to i64"));
                let shifted = self.ir.temp(format!("lshr i128 {value}, 64"));
                let high = self.ir.temp(format!("trunc i128 {shifted} to i64"));
                let out_high = self.ir.offset(output, 8);
                self.ir
                    .line(format!("store i64 {low}, ptr {output}, align 1"));
                self.ir
                    .line(format!("store i64 {high}, ptr {out_high}, align 1"));
            }
            _ => {
                let (ty, integer) = match kind {
                    PartKind::Boolean => ("i8", "i8"),
                    PartKind::Character => ("i32", "i32"),
                    PartKind::Float32 => ("float", "i32"),
                    PartKind::Float64 => ("double", "i64"),
                    _ => unreachable!(),
                };
                let value = self.ir.temp(format!("load {ty}, ptr {payload}, align 1"));
                let bits = if ty == integer {
                    value
                } else {
                    self.ir.temp(format!("bitcast {ty} {value} to {integer}"))
                };
                let bits = if integer == "i64" {
                    bits
                } else {
                    self.ir.temp(format!("zext {integer} {bits} to i64"))
                };
                self.ir
                    .line(format!("store i64 {bits}, ptr {output}, align 1"));
            }
        }
        Ok(())
    }
    pub(super) fn format_integer(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let slot = self.string_slot(&arguments[0])?;
        let data = self.ir.temp(format!("load ptr, ptr {slot}, align 1"));
        let length = self.ir.offset(&slot, 8);
        let capacity = self.ir.temp(format!("load i64, ptr {length}, align 1"));
        let (ty, value) = self.scalar(&arguments[1])?;
        let signed = matches!(
            self.module.program.hir.types.get(ty),
            Ty::Integer { signed: true, .. }
        );
        let count = self.format_128(&value, signed, &data, &capacity)?;
        let target = self.address(destination)?;
        self.store_scalar(&target.pointer, target.ty, &count)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    pub(super) fn format_128(
        &mut self,
        value: &str,
        signed: bool,
        buffer: &str,
        capacity: &str,
    ) -> Result<String, Error> {
        self.module.runtime_import(
            "cavo_rt_format_128",
            "declare i64 @cavo_rt_format_128(ptr, i64, i64, i64, i32)",
        )?;
        let low = self.ir.temp(format!("trunc i128 {value} to i64"));
        let shifted = self.ir.temp(format!("lshr i128 {value}, 64"));
        let high = self.ir.temp(format!("trunc i128 {shifted} to i64"));
        Ok(self.ir.temp(format!("call i64 @cavo_rt_format_128(ptr {buffer}, i64 {capacity}, i64 {low}, i64 {high}, i32 {})", u8::from(signed))))
    }
}
