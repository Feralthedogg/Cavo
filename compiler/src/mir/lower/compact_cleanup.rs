//! Compact straight-line storage cleanup after the builder has finished
//! sharing cleanup tails. Executable cleanup and independently entered
//! suffixes keep their own blocks.
use super::*;

pub(super) fn run(body: &mut Body) {
    let (links, interior) = cleanup_links(body);
    let mut removed = vec![false; body.blocks.len()];
    for (index, start) in links.iter().enumerate() {
        if interior[index] {
            continue;
        }
        let mut link = *start;
        while let Some(target) = link {
            let target = target.0 as usize;
            append(body, index, target);
            removed[target] = true;
            link = links[target];
        }
    }
    if removed.iter().any(|&removed| removed) {
        renumber(body, &removed);
    }
}

fn cleanup_links(body: &mut Body) -> (Vec<Option<BlockId>>, Vec<bool>) {
    let mut predecessors = vec![0_u8; body.blocks.len()];
    for block in &mut body.blocks {
        for target in targets(&mut block.terminator) {
            let count = &mut predecessors[target.0 as usize];
            *count = count.saturating_add(1);
        }
    }
    let mut interior = vec![false; body.blocks.len()];
    let links = body
        .blocks
        .iter()
        .map(|block| {
            let target = storage_cleanup(block)?;
            let next = body.block(target);
            if target == body.entry
                || predecessors[target.0 as usize] != 1
                || next.cleanup != block.cleanup
                || storage_cleanup(next).is_none()
            {
                return None;
            }
            interior[target.0 as usize] = true;
            Some(target)
        })
        .collect();
    (links, interior)
}

fn storage_cleanup(block: &Block) -> Option<BlockId> {
    let Terminator::Goto(target) = block.terminator else {
        return None;
    };
    (block.cleanup.is_some()
        && !block.scalar_contract_guard
        && !block.statements.is_empty()
        && block.statements.iter().all(|statement| {
            matches!(
                statement.kind,
                StatementKind::StorageDead(_) | StatementKind::ExitScope(_)
            )
        }))
    .then_some(target)
}

fn append(body: &mut Body, head: usize, tail: usize) {
    let tail = &mut body.blocks[tail];
    let Terminator::Goto(next) = tail.terminator else {
        unreachable!("storage cleanup has a single exit");
    };
    let span = tail.span;
    let statements = std::mem::take(&mut tail.statements);
    let head = &mut body.blocks[head];
    head.statements.extend(statements);
    head.terminator = Terminator::Goto(next);
    head.span = span;
}

fn renumber(body: &mut Body, removed: &[bool]) {
    let mut next = 0;
    let mapping: Vec<_> = removed
        .iter()
        .map(|&removed| {
            if removed {
                return None;
            }
            let id = BlockId(next);
            next += 1;
            Some(id)
        })
        .collect();
    let mut old_ids = mapping.iter();
    body.blocks.retain_mut(|block| {
        if old_ids.next().expect("one mapping per block").is_none() {
            return false;
        }
        for target in targets(&mut block.terminator) {
            *target = mapping[target.0 as usize].expect("surviving edges keep their targets");
        }
        true
    });
    body.entry = mapping[body.entry.0 as usize].expect("entry block is preserved");
}

// Count and rewrite all structural edges, including both targets of a
// constant switch. Dataflow ignores its untaken arm, but MIR still names it.
fn targets(exit: &mut Terminator) -> impl Iterator<Item = &mut BlockId> {
    match exit {
        Terminator::Goto(next) => [Some(next), None, None],
        Terminator::Poll { normal, cancel, .. } => [Some(normal), Some(cancel), None],
        Terminator::Spawn {
            normal,
            panic,
            cancel,
            ..
        }
        | Terminator::Call {
            normal,
            panic,
            cancel,
            ..
        }
        | Terminator::DynCall {
            normal,
            panic,
            cancel,
            ..
        } => [Some(normal), Some(panic), Some(cancel)],
        Terminator::TaskDrain { next, abort, .. } => [Some(next), Some(abort), None],
        Terminator::IteratorNext { some, none, .. } => [Some(some), Some(none), None],
        Terminator::Switch { yes, no, .. } => [Some(yes), Some(no), None],
        Terminator::Checked { normal, trap, .. } | Terminator::Bounds { normal, trap, .. } => {
            [Some(normal), Some(trap), None]
        }
        Terminator::Drop { next, unwind, .. } => [Some(next), Some(unwind), None],
        Terminator::Return
        | Terminator::Resume(_)
        | Terminator::Abort
        | Terminator::Unreachable => [None, None, None],
    }
    .into_iter()
    .flatten()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::FileId;

    fn block(terminator: Terminator, statement: Option<StatementKind>) -> Block {
        let span = Span::new(FileId(0), 0, 0);
        Block {
            statements: statement
                .into_iter()
                .map(|kind| Statement { kind, span })
                .collect(),
            terminator,
            span,
            cleanup: Some(ExitKind::Normal),
            scalar_contract_guard: false,
        }
    }

    #[test]
    fn compacts_storage_order_and_keeps_shared_suffix_drain_and_drop() {
        use StatementKind::{ExitScope, StorageDead};
        use Terminator::*;
        let mut body = Body {
            definition: hir::DefId(0),
            result: TyId::VOID,
            locals: Vec::new(),
            scopes: Vec::new(),
            blocks: vec![
                block(
                    Switch {
                        condition: Operand::Constant {
                            value: hir::Constant::Bool(true),
                            ty: TyId::BOOL,
                        },
                        yes: BlockId(1),
                        no: BlockId(4),
                    },
                    None,
                ),
                block(Goto(BlockId(2)), Some(StorageDead(LocalId(12)))),
                block(Goto(BlockId(3)), Some(StorageDead(LocalId(7)))),
                block(Goto(BlockId(4)), Some(ExitScope(ScopeId(2)))),
                block(Goto(BlockId(5)), Some(StorageDead(LocalId(2)))),
                block(
                    TaskDrain {
                        scope: ScopeId(1),
                        registry: LocalId(3),
                        exit: crate::mir::tasks::ScopeExit::Return,
                        next: BlockId(6),
                        abort: BlockId(8),
                    },
                    None,
                ),
                block(
                    Drop {
                        place: Place::local(LocalId(0)),
                        next: BlockId(7),
                        unwind: BlockId(8),
                    },
                    None,
                ),
                block(Return, None),
                block(Abort, None),
            ],
            entry: BlockId(0),
            return_local: LocalId(0),
        };
        run(&mut body);
        assert_eq!(body.blocks.len(), 7);
        assert!(matches!(
            body.blocks[0].terminator,
            Switch {
                yes: BlockId(1),
                no: BlockId(2),
                ..
            }
        ));
        let merged = &body.blocks[1];
        assert!(matches!(merged.terminator, Goto(BlockId(2))));
        let statements: Vec<_> = merged
            .statements
            .iter()
            .map(|statement| &statement.kind)
            .collect();
        assert!(matches!(
            statements.as_slice(),
            [
                StorageDead(LocalId(12)),
                StorageDead(LocalId(7)),
                ExitScope(ScopeId(2))
            ]
        ));
        assert!(matches!(
            body.blocks[3].terminator,
            TaskDrain {
                next: BlockId(4),
                abort: BlockId(6),
                ..
            }
        ));
        assert!(matches!(
            body.blocks[4].terminator,
            Drop {
                next: BlockId(5),
                unwind: BlockId(6),
                ..
            }
        ));
    }
}
