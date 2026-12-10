//! Controls the reference machine at admission and at simulated blocking calls.
use super::*;
use mir::tasks::ScopeExit;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScheduleChoice {
    StartChild,
    DeferChild,
    WakeWaiter,
    CancelWaiter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct CallSite {
    pub caller: hir::DefId,
    pub block: mir::BlockId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SchedulePoint {
    Spawn(CallSite, hir::DefId),
    Wait(Option<CallSite>, hir::DefId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScheduleStep {
    point: SchedulePoint,
    choice: ScheduleChoice,
}

pub enum Schedule {
    Choose(Vec<ScheduleChoice>),
    Replay(Vec<ScheduleStep>),
    Explore(Vec<ScheduleChoice>),
}

pub(crate) const MAX_CHOICES: usize = 64;

impl Schedule {
    fn len(&self) -> usize {
        match self {
            Self::Choose(choices) | Self::Explore(choices) => choices.len(),
            Self::Replay(steps) => steps.len(),
        }
    }
}

impl ScheduleStep {
    pub(crate) fn choice(self) -> ScheduleChoice {
        self.choice
    }

    pub(crate) fn alternate(self) -> ScheduleChoice {
        use ScheduleChoice::*;
        match self.choice {
            StartChild => DeferChild,
            DeferChild => StartChild,
            WakeWaiter => CancelWaiter,
            CancelWaiter => WakeWaiter,
        }
    }

    pub(crate) fn encode(self) -> String {
        let (kind, site, target) = match self.point {
            SchedulePoint::Spawn(site, target) => ("spawn", Some(site), target),
            SchedulePoint::Wait(site, target) => ("wait", site, target),
        };
        let address = site.map_or_else(
            || "- -".to_owned(),
            |site| format!("{} {}", site.caller.0, site.block.0),
        );
        let choice = match self.choice {
            ScheduleChoice::StartChild | ScheduleChoice::WakeWaiter => 0,
            ScheduleChoice::DeferChild | ScheduleChoice::CancelWaiter => 1,
        };
        format!("{kind} {address} {} {choice}", target.0)
    }

    pub(crate) fn decode(line: &str) -> Option<Self> {
        use ScheduleChoice::*;
        let fields: Vec<_> = line.split_whitespace().take(6).collect();
        let &[kind, caller, block, target, choice] = fields.as_slice() else {
            return None;
        };
        let site = match (caller, block) {
            ("-", "-") => None,
            _ => Some(CallSite {
                caller: hir::DefId(caller.parse().ok()?),
                block: mir::BlockId(block.parse().ok()?),
            }),
        };
        let target = hir::DefId(target.parse().ok()?);
        let (point, choices) = match kind {
            "spawn" => (
                SchedulePoint::Spawn(site?, target),
                [StartChild, DeferChild],
            ),
            "wait" => (
                SchedulePoint::Wait(site, target),
                [WakeWaiter, CancelWaiter],
            ),
            _ => return None,
        };
        let choice = *choices.get(choice.parse::<usize>().ok()?)?;
        Some(Self { point, choice })
    }
}

pub(super) struct Scheduler {
    input: Schedule,
    trace: Vec<ScheduleStep>,
}

impl Scheduler {
    fn choose(&mut self, point: SchedulePoint) -> Result<ScheduleChoice> {
        use ScheduleChoice::*;
        let index = self.trace.len();
        let choice = match &self.input {
            Schedule::Choose(choices) => choices.get(index).copied(),
            Schedule::Replay(steps) => steps
                .get(index)
                .filter(|step| step.point == point)
                .map(|step| step.choice),
            Schedule::Explore(choices) => {
                if index >= MAX_CHOICES {
                    return Err(Error::Limit("schedule transition budget"));
                }
                choices.get(index).copied().or(Some(match point {
                    SchedulePoint::Spawn(..) => StartChild,
                    SchedulePoint::Wait(..) => WakeWaiter,
                }))
            }
        }
        .ok_or(Error::Undefined(
            "schedule diverged at an execution boundary",
        ))?;
        if !matches!(
            (point, choice),
            (SchedulePoint::Spawn(..), StartChild | DeferChild)
                | (SchedulePoint::Wait(..), WakeWaiter | CancelWaiter)
        ) {
            return Err(Error::Undefined(
                "schedule choice does not match the boundary",
            ));
        }
        self.trace.push(ScheduleStep { point, choice });
        Ok(choice)
    }
}

pub(super) struct Task {
    state: TaskState,
    observed: bool,
}

enum TaskState {
    Pending {
        definition: hir::DefId,
        arguments: Vec<Value>,
        site: CallSite,
        cancelled: bool,
    },
    Running,
    Completed(Option<Outcome>),
}

impl Machine<'_> {
    pub fn run_scheduled(
        &mut self,
        name: &str,
        arguments: Vec<Value>,
        input: Schedule,
    ) -> (Result<Outcome>, Vec<ScheduleStep>) {
        if input.len() > self.remaining {
            return (
                Err(Error::Limit("schedule exceeds the execution budget")),
                Vec::new(),
            );
        }
        self.scheduler = Some(Scheduler {
            input,
            trace: Vec::new(),
        });
        let outcome = self.run(name, arguments);
        let scheduler = self.scheduler.take().expect("running an explicit schedule");
        let outcome = outcome.and_then(|outcome| {
            let consumed = if matches!(scheduler.input, Schedule::Explore(_)) {
                scheduler.input.len() <= scheduler.trace.len()
            } else {
                scheduler.input.len() == scheduler.trace.len()
            };
            if !consumed {
                return Err(Error::Undefined("schedule has unused decisions"));
            }
            Ok(outcome)
        });
        (outcome, scheduler.trace)
    }

    pub(super) fn virtual_wait(
        &mut self,
        definition: hir::DefId,
        site: Option<CallSite>,
    ) -> Result<Outcome> {
        let ty = self.program.hir.definitions[definition].ty;
        if !matches!(
            self.program.hir.types.get(ty),
            Ty::Function {
                result: TyId::VOID,
                ..
            }
        ) {
            return Err(Error::Unsupported("a virtual wait must return unit"));
        }
        let choice = self.choose(
            SchedulePoint::Wait(site, definition),
            ScheduleChoice::WakeWaiter,
        )?;
        Ok(if choice == ScheduleChoice::CancelWaiter {
            Outcome::Cancelled
        } else {
            Outcome::Returned(Value::unit())
        })
    }

    fn choose(&mut self, point: SchedulePoint, default: ScheduleChoice) -> Result<ScheduleChoice> {
        self.scheduler
            .as_mut()
            .map_or(Ok(default), |schedule| schedule.choose(point))
    }

    pub(super) fn admit_child(
        &mut self,
        site: CallSite,
        definition: hir::DefId,
        arguments: Vec<Value>,
    ) -> Result<usize> {
        let choice = self.choose(
            SchedulePoint::Spawn(site, definition),
            ScheduleChoice::StartChild,
        )?;
        let id = self.tasks.len();
        self.tasks.push(Task {
            state: TaskState::Pending {
                definition,
                arguments,
                site,
                cancelled: false,
            },
            observed: false,
        });
        if choice == ScheduleChoice::StartChild {
            self.complete_task(id)?;
        }
        Ok(id)
    }

    pub(super) fn request_task_cancel(&mut self, task: usize) -> Result<()> {
        let record = self
            .tasks
            .get_mut(task)
            .ok_or(Error::Undefined("invalid task record"))?;
        if let TaskState::Pending { cancelled, .. } = &mut record.state {
            *cancelled = true;
        }
        Ok(())
    }

    fn complete_task(&mut self, task: usize) -> Result<()> {
        let state = &mut self.tasks[task].state;
        if matches!(state, TaskState::Completed(_)) {
            return Ok(());
        }
        let TaskState::Pending {
            definition,
            arguments,
            site,
            cancelled,
        } = std::mem::replace(state, TaskState::Running)
        else {
            return Err(Error::Undefined("task is already running"));
        };
        let outcome = if cancelled {
            for value in arguments {
                self.discard_task_value(value)?;
            }
            Outcome::Cancelled
        } else {
            self.invoke_at(definition, arguments, Some(site))?
        };
        if outcome == Outcome::Aborted {
            return Err(Error::Trap("child aborted"));
        }
        self.tasks[task].state = TaskState::Completed(Some(outcome));
        Ok(())
    }

    fn discard_task_value(&mut self, value: Value) -> Result<()> {
        if !self.drop_value(value)? {
            return Err(Error::Trap("task cleanup failed"));
        }
        Ok(())
    }

    pub(super) fn observe_task(&mut self, task: usize, keep: bool) -> Result<Option<Outcome>> {
        self.release_observation(task)?;
        if keep {
            self.complete_task(task)?;
            return Ok(self.take_outcome(task));
        }
        if let Some(Outcome::Returned(value)) = self.take_outcome(task) {
            self.discard_task_value(value)?;
        }
        Ok(None)
    }

    pub(super) fn release_observation(&mut self, task: usize) -> Result<()> {
        let record = self
            .tasks
            .get_mut(task)
            .ok_or(Error::Undefined("invalid task observation"))?;
        if std::mem::replace(&mut record.observed, true) {
            return Err(Error::Undefined("task observation used twice"));
        }
        Ok(())
    }

    fn take_outcome(&mut self, task: usize) -> Option<Outcome> {
        match &mut self.tasks[task].state {
            TaskState::Completed(outcome) => outcome.take(),
            _ => None,
        }
    }

    pub(super) fn drain(
        &mut self,
        registry: mir::LocalId,
        exit: ScopeExit,
        frame: &mut Frame<'_>,
    ) -> Result<()> {
        let tasks = frame
            .registries
            .remove(&registry)
            .ok_or(Error::Undefined("registry drained twice"))?;
        if exit.requests_cancellation() {
            for &task in &tasks {
                self.request_task_cancel(task)?;
            }
        }
        for task in tasks {
            self.complete_task(task)?;
            if let Some(Outcome::Returned(value)) = self.take_outcome(task) {
                self.discard_task_value(value)?;
            }
        }
        Ok(())
    }
}
