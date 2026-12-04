use super::*;

/// One allocation owns the record, capture environment and eventual result.
pub(in crate::codegen) struct ChildLayout {
    pub fields: Vec<layout::Field>,
    pub capture_size: u64,
    pub capture_alignment: u64,
    pub environment: u64,
    pub out: u64,
    pub size: u64,
    pub alignment: u64,
}

impl Emitter<'_, '_> {
    pub(super) fn child_layout(&self, captures: TyId, result: TyId) -> Result<ChildLayout, Error> {
        let captures = self.module.layout(captures)?;
        let result = self.module.layout(result)?;
        let layout::Kind::Record { fields, .. } = &captures.kind else {
            return Err(self.error("spawn capture bundle has no record layout"));
        };
        let environment = aligned(HEADER, captures.alignment)
            .ok_or_else(|| self.error("task environment offset overflow"))?;
        let out = environment
            .checked_add(captures.size)
            .and_then(|end| aligned(end, result.alignment))
            .ok_or_else(|| self.error("task result offset overflow"))?;
        let size = out
            .checked_add(result.size)
            .filter(|size| *size <= i64::MAX as u64)
            .ok_or_else(|| self.error("task allocation size overflow"))?;
        let mut fields = fields.clone();
        fields.sort_by_key(|field| field.index);
        Ok(ChildLayout {
            fields,
            capture_size: captures.size,
            capture_alignment: captures.alignment,
            environment,
            out,
            size,
            alignment: 8.max(captures.alignment).max(result.alignment),
        })
    }
}

fn aligned(value: u64, alignment: u64) -> Option<u64> {
    if !alignment.is_power_of_two() {
        return None;
    }
    value
        .checked_add(alignment - 1)
        .map(|end| end & !(alignment - 1))
}
