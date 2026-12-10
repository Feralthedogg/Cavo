use super::*;

/// Cursor ranges for source argument lists. Only the editor needs these once
/// parsing is over, including the lists whose argument checks will fail.
#[derive(Default)]
pub(crate) struct ArgumentLists(Vec<ArgumentList>);

#[derive(Clone)]
pub(crate) struct ArgumentList {
    pub callee: ExprId,
    pub expression: Span,
    pub count: usize,
    pub pipeline: bool,
    start: u32,
    end: u32,
    commas: Vec<u32>,
    parent: Option<usize>,
}

impl ArgumentLists {
    pub(crate) fn relocated(&self, file: FileId, first: ExprId) -> Self {
        let mut lists = self.0.clone();
        for list in &mut lists {
            list.callee.0 += first.0;
            list.expression.file = file;
        }
        Self(lists)
    }

    pub(crate) fn at(&self, offset: u32) -> Option<&ArgumentList> {
        let mut index = self
            .0
            .partition_point(|list| list.start <= offset)
            .checked_sub(1)?;
        loop {
            let list = &self.0[index];
            if offset <= list.end {
                return Some(list);
            }
            index = list.parent?;
        }
    }
}

impl ArgumentList {
    pub(crate) fn active(&self, offset: u32) -> usize {
        self.commas.partition_point(|&end| end <= offset) + usize::from(self.pipeline)
    }
}

impl Parser<'_> {
    pub(super) fn arguments(
        &mut self,
        callee: ExprId,
        start: Span,
        pipeline: bool,
    ) -> Parsed<Vec<ExprId>> {
        let opening = self.expect(T::LeftParen)?.span;
        let parent = self.active_arguments;
        let index = self.argument_lists.as_mut().map(|lists| {
            let index = lists.0.len();
            lists.0.push(ArgumentList {
                callee,
                expression: start,
                count: 0,
                pipeline,
                start: opening.end,
                end: opening.end,
                commas: Vec::new(),
                parent,
            });
            index
        });
        self.active_arguments = index;
        let values = self.argument_values();
        let end = self.current().span.start;
        let values = values.and_then(|values| self.finish_arguments(values));
        let expression = self.span_from(start);
        if let Some(index) = index {
            let list = &mut self.argument_lists.as_mut().expect("argument recorder").0[index];
            list.end = end;
            list.expression = expression;
            list.count = values.as_ref().map_or(0, Vec::len);
        }
        self.active_arguments = parent;
        values
    }

    fn argument_values(&mut self) -> Parsed<Vec<ExprId>> {
        let mut arguments = Vec::new();
        while !self.at_argument_boundary() {
            arguments.push(self.expression()?);
            if !self.eat(T::Comma) {
                break;
            }
            if let Some(index) = self.active_arguments {
                self.argument_lists.as_mut().expect("argument recorder").0[index]
                    .commas
                    .push(self.previous.end);
            }
        }
        Ok(arguments)
    }

    fn finish_arguments(&mut self, values: Vec<ExprId>) -> Parsed<Vec<ExprId>> {
        if self.expect(T::RightParen).is_err() && !self.at_argument_boundary() {
            return Err(());
        }
        Ok(values)
    }

    fn at_argument_boundary(&self) -> bool {
        matches!(
            self.current().kind,
            T::RightParen | T::Semicolon | T::RightBrace | T::Eof
        )
    }
}
