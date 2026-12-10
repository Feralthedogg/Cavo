use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol(pub u32);

/// A compilation owns its symbols. AST/HIR names are small IDs, never copied strings.
#[derive(Clone, Debug, Default)]
pub struct Interner {
    values: Vec<Arc<str>>,
    indices: HashMap<Arc<str>, Symbol>,
}

impl Interner {
    pub fn intern(&mut self, value: &str) -> Symbol {
        if let Some(&symbol) = self.indices.get(value) {
            return symbol;
        }
        self.insert(Arc::from(value))
    }

    pub(crate) fn intern_shared(&mut self, value: &Arc<str>) -> Symbol {
        if let Some(&symbol) = self.indices.get(value) {
            return symbol;
        }
        self.insert(Arc::clone(value))
    }

    fn insert(&mut self, value: Arc<str>) -> Symbol {
        let symbol = Symbol(u32::try_from(self.values.len()).expect("symbol table exhausted"));
        self.values.push(Arc::clone(&value));
        self.indices.insert(value, symbol);
        symbol
    }

    pub fn get(&self, symbol: Symbol) -> &str {
        &self.values[symbol.0 as usize]
    }

    pub fn lookup(&self, name: &str) -> Option<Symbol> {
        self.indices.get(name).copied()
    }

    pub(crate) fn reserve_capture_lifetimes(&mut self) {
        if self.lookup("$capture0").is_none() {
            for index in 0..64 {
                self.intern(&format!("$capture{index}"));
            }
        }
    }

    pub(crate) fn capture_lifetime(&self, index: usize) -> Option<Symbol> {
        self.lookup(&format!("$capture{index}"))
    }

    pub fn entries(&self) -> impl Iterator<Item = (Symbol, &str)> {
        self.values
            .iter()
            .enumerate()
            .map(|(index, text)| (Symbol(index as u32), text.as_ref()))
    }

    pub(crate) fn into_names(self) -> Vec<Arc<str>> {
        self.values
    }
}
