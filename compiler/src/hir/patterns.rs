use super::{Pattern, PatternKind};

/// Expand only pattern tests, never the subject expression. Each alternative
/// keeps the same checked binding identities; a failed guard skips the whole arm.
pub(crate) fn alternatives(pattern: &Pattern) -> Option<Vec<Pattern>> {
    expand(pattern, 0, &mut 16_384)
}

fn expand(pattern: &Pattern, depth: usize, remaining: &mut usize) -> Option<Vec<Pattern>> {
    *remaining = remaining.checked_sub(1)?;
    if depth >= 128 {
        return None;
    }
    match &pattern.kind {
        PatternKind::Or(choices) => {
            let mut result = Vec::new();
            for choice in choices {
                result.extend(expand(choice, depth + 1, remaining)?);
            }
            Some(result)
        }
        PatternKind::Variant { fields, .. } | PatternKind::Record(fields) => {
            let fields = products(fields, depth, remaining)?;
            Some(
                fields
                    .into_iter()
                    .map(|fields| {
                        let kind = match pattern.kind {
                            PatternKind::Variant { definition, .. } => {
                                PatternKind::Variant { definition, fields }
                            }
                            _ => PatternKind::Record(fields),
                        };
                        Pattern {
                            kind,
                            ty: pattern.ty,
                            span: pattern.span,
                        }
                    })
                    .collect(),
            )
        }
        _ => Some(vec![pattern.clone()]),
    }
}

fn products(fields: &[Pattern], depth: usize, remaining: &mut usize) -> Option<Vec<Vec<Pattern>>> {
    let mut rows = vec![Vec::new()];
    for field in fields {
        let choices = expand(field, depth + 1, remaining)?;
        let count = rows.len().checked_mul(choices.len())?;
        *remaining = remaining
            .checked_sub(count.checked_mul(rows.first().map_or(1, |row| row.len() + 1))?)?;
        let mut next = Vec::with_capacity(count);
        for row in rows {
            for choice in &choices {
                let mut row = row.clone();
                row.push(choice.clone());
                next.push(row);
            }
        }
        rows = next;
    }
    Some(rows)
}
