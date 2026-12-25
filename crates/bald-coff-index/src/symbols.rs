//! An object's symbols and what is noted of them, kept in step.

use crate::SymbolIndex;
use crate::comdats::ComdatDefinition;
use bald_coff_types::Symbol;

/// An object's symbols, by symbol-table index. Changing any of them, which
/// only LTO and import aliases do, forgets the index over them.
#[derive(Clone, Debug, Default)]
pub struct Symbols {
    all: Vec<Symbol>,
    index: bald_par::Once<SymbolIndex>,
    /// The COMDAT sections' definitions, if noted of `all` as it is.
    comdats: Option<Box<[ComdatDefinition]>>,
}

impl Symbols {
    /// `all`, which `index` was noted of.
    pub fn indexed(all: Vec<Symbol>, index: SymbolIndex, comdats: Box<[ComdatDefinition]>) -> Self {
        let symbols = Self { comdats: Some(comdats), ..Self::from(all) };
        let _ = symbols.index.set(index);
        symbols
    }

    pub fn index(&self) -> &SymbolIndex {
        let index = self.index.get_or_init(|| SymbolIndex::of(&self.all));
        debug_assert_eq!(index, &SymbolIndex::of(&self.all));
        index
    }

    /// The definitions of the object's COMDAT sections; none if a symbol
    /// has changed since they were noted.
    pub fn comdats(&self) -> Option<&[ComdatDefinition]> {
        self.comdats.as_deref()
    }

    /// The symbols, to change.
    pub fn change(&mut self) -> &mut Vec<Symbol> {
        self.index = Default::default();
        self.comdats = None;
        &mut self.all
    }
}

impl From<Vec<Symbol>> for Symbols {
    fn from(all: Vec<Symbol>) -> Self {
        Self { all, index: Default::default(), comdats: None }
    }
}

impl std::ops::Deref for Symbols {
    type Target = [Symbol];
    #[inline]
    fn deref(&self) -> &[Symbol] {
        &self.all
    }
}

impl<'a> IntoIterator for &'a Symbols {
    type Item = &'a Symbol;
    type IntoIter = std::slice::Iter<'a, Symbol>;
    fn into_iter(self) -> Self::IntoIter {
        self.all.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::Symbols;
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, Symbol};

    #[test]
    fn changing_a_symbol_renews_the_index() {
        let mut symbols = Symbols::from(vec![Symbol::placeholder(); 2]);
        assert!(symbols.index().externals.is_empty());
        symbols.change()[1].storage_class = IMAGE_SYM_CLASS_EXTERNAL;
        assert_eq!(symbols.index().externals.iter().map(|external| external.index).collect::<Vec<_>>(), [1]);
    }
}
