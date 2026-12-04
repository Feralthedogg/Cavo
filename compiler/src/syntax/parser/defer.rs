use super::*;

impl Parser<'_> {
    pub(super) fn defer_statement(&mut self) -> Parsed<StmtKind> {
        let when = if self.eat(T::LeftParen) {
            let name = self.name()?;
            let when = match self.symbols.get(name.symbol) {
                "success" => DeferWhen::Success,
                "error" => DeferWhen::Error,
                "cancel" => DeferWhen::Cancel,
                "panic" => DeferWhen::Panic,
                _ => {
                    self.error(
                        "E-PARSE-DEFER-EXIT",
                        "defer selects one of success, error, cancel or panic",
                    );
                    return Err(());
                }
            };
            self.expect(T::RightParen)?;
            when
        } else {
            DeferWhen::Always
        };
        Ok(StmtKind::Defer {
            when,
            body: self.block()?,
        })
    }
}
