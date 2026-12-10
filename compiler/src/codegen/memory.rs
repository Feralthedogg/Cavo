use super::{body::Emitter, *};

const MAX_INLINE_MOVE_BYTES: u64 = 256;

impl Emitter<'_, '_> {
    pub fn copy(&mut self, destination: &str, source: &str, bytes: u64) -> Result<(), Error> {
        if bytes == 0 {
            return Ok(());
        }
        if self.module.runtime == Runtime::Llam && bytes <= MAX_INLINE_MOVE_BYTES {
            inline_move(&mut self.ir, destination, source, bytes);
            return Ok(());
        }
        self.module.declare(
            "llvm.memmove.p0.p0.i64",
            "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1 immarg)".into(),
        )?;
        self.ir.line(format!(
            "call void @llvm.memmove.p0.p0.i64(ptr {destination}, ptr {source}, i64 {bytes}, i1 false)"
        ));
        Ok(())
    }

    pub fn copy_value(&mut self, destination: &str, source: &str, ty: TyId) -> Result<(), Error> {
        let layout = self.module.layout(ty)?;
        if layout.size == 0 {
            return Ok(());
        }
        if matches!(
            layout.kind,
            layout::Kind::Scalar | layout::Kind::Pointer { words: 1 }
        ) {
            let scalar = self.module.scalar_type(ty)?;
            let value = self
                .ir
                .temp(format!("load {scalar}, ptr {source}, align 1"));
            self.ir.line(format!(
                "store {scalar} {value}, ptr {destination}, align 1"
            ));
            Ok(())
        } else {
            self.copy(destination, source, layout.size)
        }
    }
}

fn inline_move(ir: &mut ir::Writer, destination: &str, source: &str, bytes: u64) {
    // LLVM byte types preserve pointer provenance and indeterminate padding
    // in raw storage. Take the entire snapshot before the first store so
    // aliases, including partial overlaps, keep memmove semantics.
    let mut snapshot = Vec::new();
    let mut offset = 0;
    // Keep small values such as slice descriptors in machine-word chunks.
    let chunk_size = if bytes <= 16 { 8 } else { 16 };
    while offset < bytes {
        let (width, ty) = match (bytes - offset).min(chunk_size) {
            16.. => (16, "b128"),
            8.. => (8, "b64"),
            4.. => (4, "b32"),
            2.. => (2, "b16"),
            _ => (1, "b8"),
        };
        let address = ir.offset(source, offset);
        let value = ir.temp(format!("load {ty}, ptr {address}, align 1"));
        snapshot.push((offset, ty, value));
        offset += width;
    }
    for (offset, ty, value) in snapshot {
        let address = ir.offset(destination, offset);
        ir.line(format!("store {ty} {value}, ptr {address}, align 1"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_move_snapshots_every_byte_before_writing() {
        for bytes in 1..=MAX_INLINE_MOVE_BYTES {
            let mut ir = ir::Writer::new();
            inline_move(&mut ir, "%dst", "%src", bytes);
            let (read, written) = ir.text.split_at(ir.text.find("  store ").unwrap());
            assert!(!written.contains(" = load "));
            for (operations, instruction) in [(read, " = load "), (written, "  store ")] {
                let copied = operations
                    .lines()
                    .filter_map(|line| line.split_once(instruction).map(|(_, operands)| operands))
                    .map(|operands| {
                        assert!(operands.ends_with(", align 1"));
                        match operands.split_once(' ').unwrap().0.trim_end_matches(',') {
                            "b128" => 16,
                            "b64" => 8,
                            "b32" => 4,
                            "b16" => 2,
                            "b8" => 1,
                            other => panic!("unexpected copy type {other}"),
                        }
                    })
                    .sum::<u64>();
                assert_eq!(copied, bytes);
            }
        }
    }
}
