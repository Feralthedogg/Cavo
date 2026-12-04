use super::*;
use crate::syntax::ast::DeferWhen;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum NormalOutcome {
    Success,
    Error,
}

pub(super) fn selected(when: DeferWhen, reason: ExitKind, outcome: NormalOutcome) -> bool {
    match when {
        DeferWhen::Always => true,
        DeferWhen::Success => reason == ExitKind::Normal && outcome == NormalOutcome::Success,
        DeferWhen::Error => reason == ExitKind::Normal && outcome == NormalOutcome::Error,
        DeferWhen::Cancel => reason == ExitKind::Cancel,
        DeferWhen::Panic => reason == ExitKind::Panic,
    }
}

impl Builder<'_> {
    pub(super) fn return_cleanup(&mut self, span: Span) -> Result<(), LowerError> {
        let exit = super::super::tasks::ScopeExit::Return;
        let classified = self.source.statements.iter().any(|s| {
            matches!(
                s.kind,
                S::Defer {
                    when: DeferWhen::Success | DeferWhen::Error,
                    ..
                }
            )
        });
        let Some(error) = self.result_error_variant().filter(|_| classified) else {
            let target = self.cleanup_to_exit(0, self.returned, ExitKind::Normal, exit)?;
            self.terminate(Terminator::Goto(target));
            return Ok(());
        };
        let condition = self.materialize(
            TyId::BOOL,
            Rvalue::IsVariant {
                place: Place::local(self.body.return_local),
                variant: error,
            },
            span,
        )?;
        let yes = self.cleanup_outcome(
            0,
            self.returned,
            ExitKind::Normal,
            exit,
            NormalOutcome::Error,
        )?;
        let no = self.cleanup_outcome(
            0,
            self.returned,
            ExitKind::Normal,
            exit,
            NormalOutcome::Success,
        )?;
        self.terminate(Terminator::Switch { condition, yes, no });
        Ok(())
    }

    fn result_error_variant(&self) -> Option<hir::DefId> {
        let Ty::Named { definition, .. } = self.program.types.get(self.source.result) else {
            return None;
        };
        if self.program.tasks.result != Some(*definition) {
            return None;
        }
        let enumeration = self
            .program
            .enums
            .iter()
            .find(|e| e.definition == *definition)?;
        enumeration.variants.iter().copied().find(|variant| {
            let Ty::Function { parameters, .. } = self.program.types.get(self.program.definitions[*variant].ty) else { return false; };
            matches!(parameters.as_slice(), [parameter] if matches!(self.program.types.get(*parameter), Ty::Parameter { owner, index: 1 } if owner == definition))
        })
    }
}
