use super::*;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn io_operation(
        &mut self,
        role: crate::contracts::Intrinsic,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        if matches!(
            role,
            crate::contracts::Intrinsic::IoWrite
                | crate::contracts::Intrinsic::IoWriteBytes
                | crate::contracts::Intrinsic::IoWriteFormat
                | crate::contracts::Intrinsic::IoWriteStyled
        ) {
            let data = self.pointer_target(&arguments[0], &state);
            self.check(&data, Access::Read, &state);
            if matches!(
                role,
                crate::contracts::Intrinsic::IoWriteFormat
                    | crate::contracts::Intrinsic::IoWriteStyled
            ) {
                let inner = data
                    .locations
                    .first()
                    .map(|location| self.location_type(location))
                    .unwrap_or(TyId::ERROR);
                let value = self.read_value(&data, inner, &state);
                let strings = self.pointer_target(&value, &state);
                self.check(&strings, Access::Read, &state);
            }
        }
        if role == crate::contracts::Intrinsic::IoWriteStyled {
            let styles = self.pointer_target(&arguments[1], &state);
            self.check(&styles, Access::Read, &state);
        }
        let written = self.pointer_target(&arguments[role.io_parameters().written], &state);
        self.check(&written, Access::Write, &state);
        self.store(&written, Value::default(), &mut state);
        // LLAM ends access to both borrowed buffers before either edge. The
        // count is initialized before admission and retains confirmed progress.
        let cancelled = state.clone();
        let result = self.resolve(destination, &state);
        self.store(&result, Value::default(), &mut state);
        vec![(exits[0], state), (exits[2], cancelled)]
    }

    pub(super) fn format_prepare(
        &mut self,
        arguments: &[Value],
        destination: &Place,
        normal: BlockId,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let value = self.pointer_target(&arguments[0], &state);
        self.check(&value, Access::Read, &state);
        let inner = value
            .locations
            .first()
            .map(|location| self.location_type(location))
            .unwrap_or(TyId::ERROR);
        let captured = self.read_value(&value, inner, &state);
        let text = self.pointer_target(&captured, &state);
        self.check(&text, Access::Read, &state);
        let spec = self.pointer_target(&arguments[1], &state);
        self.check(&spec, Access::Read, &state);
        for output in &arguments[2..] {
            let target = self.pointer_target(output, &state);
            self.check(&target, Access::Write, &state);
            self.store(&target, Value::default(), &mut state);
        }
        let result = self.resolve(destination, &state);
        self.store(&result, Value::default(), &mut state);
        vec![(normal, state)]
    }

    pub(super) fn sys_io_operation(
        &mut self,
        role: crate::contracts::Intrinsic,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        use crate::contracts::Intrinsic as I;
        let (reads, writes): (&[usize], &[usize]) = match role {
            I::System(operation) => operation.accesses(),
            I::EnvArgsLen | I::SysClose | I::SysFsSync | I::SysIsTimeout => (&[], &[]),
            I::EnvArgLen | I::SysNetLocalPort => (&[], &[1]),
            I::SysNetAccept => (&[], &[2]),
            I::SysNetConnect => (&[0], &[4]),
            I::SysNetBind | I::SysUdpBind => (&[0], &[3]),
            I::SysUdpSend => (&[1, 2], &[5]),
            I::SysUdpRecv => (&[], &[1, 2, 3]),
            I::SysProcessStatus => (&[0, 1], &[3, 4]),
            I::SysProcessOutput => (&[0, 1], &[3, 4, 5, 6, 7, 8]),
            I::EnvArgCopy => (&[], &[1, 2]),
            I::EnvVarLen => (&[0], &[1]),
            I::EnvVarCopy => (&[0], &[1, 2]),
            I::SysHashSeed => (&[], &[0, 1]),
            I::SysRead | I::SysNetRead => (&[], &[1, 3]),
            I::SysWrite | I::SysNetWrite => (&[1], &[4]),
            I::SysFsOpen => (&[0], &[2]),
            I::SysFsStat => (&[0], &[1, 2]),
            I::SysFsRemove => (&[0], &[]),
            I::SysFsControl => (&[], &[3]),
            I::SysFsReadAt => (&[], &[1, 3]),
            I::SysFsWriteAt => (&[1], &[3]),
            I::SysFsRename => (&[0, 1], &[]),
            I::SysFsSyncDir | I::SysFsCreateDir => (&[0], &[]),
            I::SysFsReadDir => (&[0], &[1, 2]),
            I::SysNetResolve => (&[0], &[3, 4]),
            _ => (&[], &[]),
        };
        for &index in reads {
            let target = self.pointer_target(&arguments[index], &state);
            self.check(&target, Access::Read, &state);
        }
        for &index in writes {
            let target = self.pointer_target(&arguments[index], &state);
            self.check(&target, Access::Write, &state);
            self.store(&target, Value::default(), &mut state);
        }
        let cancelled = state.clone();
        let result = self.resolve(destination, &state);
        self.store(&result, Value::default(), &mut state);
        if crate::sys_io::parks(role) {
            vec![(exits[0], state), (exits[2], cancelled)]
        } else {
            vec![(exits[0], state)]
        }
    }
}
