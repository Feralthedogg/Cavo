use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    Imports,
    Items,
}

impl Parser<'_> {
    pub(super) fn module_name(&mut self) -> Parsed<(Vec<Name>, Option<Span>)> {
        if self.eat_kw(K::Module) {
            let start = self.previous;
            let name = self.module_path()?;
            Ok((name, Some(self.span_from(start))))
        } else {
            Ok((Vec::new(), None))
        }
    }

    pub(super) fn module(&mut self) {
        let (name, declaration) = self.module_name().unwrap_or_else(|()| {
            self.recover(false);
            (Vec::new(), None)
        });
        let mut imports = Vec::new();
        let mut items = Vec::new();
        let mut section = Section::Imports;
        while !self.at(T::Eof) {
            let position = (self.position, self.pending);
            let parsed = if self.eat_kw(K::Module) {
                self.module_order_error("module must be the first declaration in its file", "move the module declaration before all imports and items; declare it only once");
                self.module_path().map(|_| ())
            } else if self.eat_kw(K::Import) {
                let start = self.previous;
                if section == Section::Items {
                    self.module_order_error("imports must appear before ordinary items", "move this import after the module declaration and before the first ordinary item");
                }
                self.module_path().map(|path| {
                    imports.push(Import {
                        path,
                        span: self.span_from(start),
                    })
                })
            } else {
                section = Section::Items;
                self.item().map(|item| items.push(item))
            };
            if parsed.is_err() {
                self.recover(false);
            }
            if position == (self.position, self.pending) {
                self.bump();
            }
        }
        self.ast.modules.push(Module {
            file: self.file,
            name,
            declaration,
            imports,
            items,
        });
    }

    fn module_path(&mut self) -> Parsed<Vec<Name>> {
        let path = self.declaration_path()?;
        self.expect(T::Semicolon)?;
        Ok(path)
    }

    fn module_order_error(&mut self, message: &str, help: &str) {
        report(
            self.diagnostics,
            Diagnostic::error("E-PARSE-MODULE-ORDER", message, self.previous)
                .primary_label("this declaration is out of order")
                .help(help),
        );
    }
}
