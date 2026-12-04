//! Validation stays in managed code: a long input retains cancellation polls.
//! Every continuation load is dominated by its byte-length check.
use super::{body::Emitter, place::Address, *};

struct Scan {
    data: String,
    length: String,
    cursor: String,
    error_length: String,
    head: String,
    failed: String,
}

impl Emitter<'_, '_> {
    pub(super) fn string_as_str(
        &mut self,
        argument: &mir::Operand,
        destination: &mir::Place,
    ) -> Result<(), Error> {
        let (ty, storage) = self.scalar(argument)?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("string_as_str requires a String receiver reference"));
        };
        let field = self.field(*inner, None, 0)?;
        let vec_storage = self.ir.offset(&storage, field.offset);
        let data = self
            .ir
            .temp(format!("load ptr, ptr {vec_storage}, align 1"));
        let length_slot = self.ir.offset(&vec_storage, 8);
        let length = self
            .ir
            .temp(format!("load i64, ptr {length_slot}, align 1"));
        let target = self.address(destination)?;
        self.ir
            .line(format!("store ptr {data}, ptr {}, align 1", target.pointer));
        let out_length = self.ir.offset(&target.pointer, 8);
        self.ir
            .line(format!("store i64 {length}, ptr {out_length}, align 1"));
        Ok(())
    }

    pub(super) fn str_from_utf8(
        &mut self,
        argument: &mir::Operand,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let source = self.string_slot(argument)?;
        let data = self.ir.temp(format!("load ptr, ptr {source}, align 1"));
        let length_slot = self.ir.offset(&source, 8);
        let length = self
            .ir
            .temp(format!("load i64, ptr {length_slot}, align 1"));
        let scan = Scan {
            data,
            length,
            cursor: self.ir.alloca(8, 8),
            error_length: self.ir.alloca(8, 8),
            head: self.ir.fresh("utf8_scan"),
            failed: self.ir.fresh("utf8_invalid"),
        };
        self.ir
            .line(format!("store i64 0, ptr {}, align 8", scan.cursor));
        self.ir.line(format!("br label %{}", scan.head));
        let valid = self.ir.fresh("utf8_valid");
        self.utf8_scan(&scan, &valid, &labels[2])?;
        let target = self.address(destination)?;
        let [ok, err] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("UTF-8 conversion has no Result variants"))?;
        self.ir.start(&valid);
        let output = self.vector_payload(&target, ok)?;
        self.copy(&output.pointer, &source, 16)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.ir.start(&scan.failed);
        let output = self.vector_payload(&target, err)?;
        self.utf8_error(&scan, &output)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn utf8_scan(&mut self, scan: &Scan, valid: &str, cancelled: &str) -> Result<(), Error> {
        self.ir.start(&scan.head);
        let read = self.ir.fresh("utf8_next");
        self.poll(mir::PollReason::Loop, &[read.clone(), cancelled.into()])?;
        self.ir.start(&read);
        let index = self
            .ir
            .temp(format!("load i64, ptr {}, align 8", scan.cursor));
        let present = self
            .ir
            .temp(format!("icmp ult i64 {index}, {}", scan.length));
        let lead_block = self.ir.fresh("utf8_lead");
        self.ir.line(format!(
            "br i1 {present}, label %{lead_block}, label %{valid}"
        ));
        self.ir.start(&lead_block);
        let lead = self.utf8_byte(scan, &index);
        let ascii = self.ir.temp(format!("icmp ult i8 {lead}, 128"));
        let single = self.ir.fresh("utf8_ascii");
        let multi = self.ir.fresh("utf8_multibyte");
        self.ir
            .line(format!("br i1 {ascii}, label %{single}, label %{multi}"));
        self.ir.start(&single);
        self.utf8_advance(scan, &index, 1);
        self.ir.start(&multi);
        for (width, low, high) in [(2, 194, 223), (3, 224, 239), (4, 240, 244)] {
            let starts = self.utf8_range(&lead, &low.to_string(), &high.to_string());
            let sequence = self.ir.fresh("utf8_sequence");
            let other = self.ir.fresh("utf8_other_lead");
            self.ir
                .line(format!("br i1 {starts}, label %{sequence}, label %{other}"));
            self.ir.start(&sequence);
            self.utf8_sequence(scan, &index, &lead, width);
            self.ir.start(&other);
        }
        self.utf8_fail(scan, 1);
        Ok(())
    }

    fn utf8_sequence(&mut self, scan: &Scan, index: &str, lead: &str, width: u8) {
        for offset in 1..width {
            let position = self.ir.temp(format!("add i64 {index}, {offset}"));
            let present = self
                .ir
                .temp(format!("icmp ult i64 {position}, {}", scan.length));
            let read = self.ir.fresh("utf8_continuation");
            let short = self.ir.fresh("utf8_incomplete");
            self.ir
                .line(format!("br i1 {present}, label %{read}, label %{short}"));
            self.ir.start(&short);
            self.utf8_fail(scan, 0);
            self.ir.start(&read);
            let byte = self.utf8_byte(scan, &position);
            let (low, high) = if offset == 1 {
                self.utf8_second_range(lead, width)
            } else {
                ("128".into(), "191".into())
            };
            let valid = self.utf8_range(&byte, &low, &high);
            let next = self.ir.fresh("utf8_continuation_valid");
            let invalid = self.ir.fresh("utf8_bad_continuation");
            self.ir
                .line(format!("br i1 {valid}, label %{next}, label %{invalid}"));
            self.ir.start(&invalid);
            self.utf8_fail(scan, offset);
            self.ir.start(&next);
        }
        self.utf8_advance(scan, index, width);
    }

    fn utf8_second_range(&mut self, lead: &str, width: u8) -> (String, String) {
        let (lower_lead, upper_lead, minimum, maximum) = match width {
            3 => (224, 237, 160, 159), // exclude overlong sequences and surrogates
            4 => (240, 244, 144, 143), // exclude overlong sequences and > U+10FFFF
            _ => return ("128".into(), "191".into()),
        };
        let lower = self.ir.temp(format!("icmp eq i8 {lead}, {lower_lead}"));
        let upper = self.ir.temp(format!("icmp eq i8 {lead}, {upper_lead}"));
        let low = self
            .ir
            .temp(format!("select i1 {lower}, i8 {minimum}, i8 128"));
        let high = self
            .ir
            .temp(format!("select i1 {upper}, i8 {maximum}, i8 191"));
        (low, high)
    }

    fn utf8_range(&mut self, value: &str, low: &str, high: &str) -> String {
        let lower = self.ir.temp(format!("icmp uge i8 {value}, {low}"));
        let upper = self.ir.temp(format!("icmp ule i8 {value}, {high}"));
        self.ir.temp(format!("and i1 {lower}, {upper}"))
    }

    fn utf8_byte(&mut self, scan: &Scan, index: &str) -> String {
        let pointer = self
            .ir
            .temp(format!("getelementptr i8, ptr {}, i64 {index}", scan.data));
        self.ir.temp(format!("load i8, ptr {pointer}, align 1"))
    }

    fn utf8_advance(&mut self, scan: &Scan, index: &str, width: u8) {
        let next = self.ir.temp(format!("add i64 {index}, {width}"));
        self.ir
            .line(format!("store i64 {next}, ptr {}, align 8", scan.cursor));
        self.ir.line(format!("br label %{}", scan.head));
    }

    fn utf8_fail(&mut self, scan: &Scan, length: u8) {
        self.ir.line(format!(
            "store i64 {length}, ptr {}, align 8",
            scan.error_length
        ));
        self.ir.line(format!("br label %{}", scan.failed));
    }

    fn utf8_error(&mut self, scan: &Scan, output: &Address) -> Result<(), Error> {
        for (index, slot) in [&scan.cursor, &scan.error_length].into_iter().enumerate() {
            let value = self.ir.temp(format!("load i64, ptr {slot}, align 8"));
            let field = self.field(output.ty, None, index as u32)?;
            let target = self.ir.offset(&output.pointer, field.offset);
            self.store_scalar(&target, field.ty, &value)?;
        }
        Ok(())
    }
}
