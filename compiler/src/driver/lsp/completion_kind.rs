use crate::syntax::ast::ItemKind;

pub(crate) fn of_item(kind: &ItemKind) -> u8 {
    match kind {
        ItemKind::Function(_) => 3,
        ItemKind::Global(_) => 6,
        ItemKind::Enum { .. } => 13,
        ItemKind::Trait { .. } => 8,
        ItemKind::Record { .. } => 22,
        _ => 7,
    }
}
