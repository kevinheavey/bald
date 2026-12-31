//! An object's symbols and what is noted of them, kept in step.

use crate::SymbolIndex;
use crate::comdats::ComdatDefinition;
use bald_coff_types::{Symbol, SymbolRecord};
use rayon::iter::{IndexedParallelIterator, ParallelIterator as _};

/// An object's symbols, by symbol-table index: read from its file each time,
/// as decoding a large link's tens of millions took a gigabyte. Changing any
/// of them, which only LTO and import aliases do, decodes them all, and
/// forgets the index over them.
#[derive(Clone, Debug, Default)]
pub struct Symbols<'a> {
    table: Table<'a>,
    index: bald_par::Once<SymbolIndex>,
    /// The COMDAT sections' definitions, if noted of the symbols as they are.
    comdats: Option<Box<[ComdatDefinition]>>,
}

#[derive(Clone, Debug)]
enum Table<'a> {
    File(Records<'a>),
    Changed(Vec<Symbol>),
}

impl Default for Table<'_> {
    fn default() -> Self {
        Self::Changed(Vec::new())
    }
}

/// A file's symbol records.
#[derive(Clone, Debug)]
pub struct Records<'a> {
    bytes: &'a [u8],
    /// Where they start in the file.
    start: u32,
    count: u32,
    /// Whether they are bigobj's 20 bytes each, not 18.
    big: bool,
    /// A bit for each that is auxiliary, and so no symbol, if there are any.
    auxiliary: Box<[u64]>,
}

impl<'a> Records<'a> {
    /// The `count` records at `start` in `data`; `None` if they are not in it.
    pub fn new(data: &'a [u8], start: usize, count: usize, big: bool) -> Option<Self> {
        let bytes = data.get(start..start.checked_add(count.checked_mul(if big { 20 } else { 18 })?)?)?;
        let auxiliary = vec![0; count.div_ceil(64)].into();
        Some(Self { bytes, start: u32::try_from(start).ok()?, count: u32::try_from(count).ok()?, big, auxiliary })
    }
    pub fn len(&self) -> usize {
        self.count as usize
    }
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }
    /// The records in `range` belong to the symbol before them.
    pub fn set_auxiliary(&mut self, range: std::ops::Range<usize>) {
        range.for_each(|at| self.auxiliary[at / 64] |= 1 << (at % 64));
    }
    /// The record at `index`, whatever it is.
    #[inline]
    pub fn decode(&self, index: usize) -> Symbol {
        if self.big {
            let at = index * 20;
            let bytes: &[u8; 20] = self.bytes[at..at + 20].try_into().expect("20 bytes");
            let word = |at: usize| u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]);
            Symbol {
                name_raw: bytes[..8].try_into().expect("8 bytes"),
                at: self.start + at as u32,
                value: word(8),
                section_number: word(12) as i32,
                sym_type: u16::from_le_bytes([bytes[16], bytes[17]]),
                storage_class: bytes[18],
                aux_count: bytes[19],
            }
        } else {
            let at = index * 18;
            let record = bald_binary_read::FixedRecord::at(self.bytes, at).expect("a record of the table");
            SymbolRecord(record).decode(self.start + at as u32)
        }
    }
    #[inline]
    fn at(&self, index: usize) -> Symbol {
        if self.auxiliary[index / 64] >> (index % 64) & 1 != 0 { Symbol::placeholder() } else { self.decode(index) }
    }
}

impl<'a> Symbols<'a> {
    /// The end of a run of records, extended past any auxiliary records
    /// that would otherwise be separated from their symbol. Edited tables
    /// have no auxiliary bitmap and stay in one piece.
    pub fn run_end(&self, start: usize, size: usize) -> usize {
        let Table::File(records) = &self.table else { return self.len() };
        let mut end = start.saturating_add(size).min(self.len());
        while end < self.len() && records.auxiliary[end / 64] >> (end % 64) & 1 != 0 {
            end += 1;
        }
        end
    }

    /// Those of `records`, which `index` and `comdats` were noted of.
    pub fn indexed(records: Records<'a>, index: SymbolIndex, comdats: Box<[ComdatDefinition]>) -> Self {
        let symbols = Self { table: Table::File(records), index: Default::default(), comdats: Some(comdats) };
        let _ = symbols.index.set(index);
        symbols
    }

    pub fn len(&self) -> usize {
        match &self.table {
            Table::File(records) => records.len(),
            Table::Changed(symbols) => symbols.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The symbol at `index`, which there has to be.
    #[inline]
    pub fn at(&self, index: usize) -> Symbol {
        match &self.table {
            Table::File(records) => records.at(index),
            Table::Changed(symbols) => symbols[index],
        }
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<Symbol> {
        (index < self.len()).then(|| self.at(index))
    }

    /// The same as [`Self::get`], but never a call: for the loop over all relocations in `bald-pe-section-gc`. `at` does not share the code,
    /// because the compiler then copies it into other callers too, which slows them down.
    #[inline(always)]
    pub fn get_inline(&self, index: usize) -> Option<Symbol> {
        if index >= self.len() {
            return None;
        }
        Some(match &self.table {
            Table::File(records) if records.auxiliary[index / 64] >> (index % 64) & 1 != 0 => Symbol::placeholder(),
            Table::File(records) => records.decode(index),
            Table::Changed(symbols) => symbols[index],
        })
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Symbol> + DoubleEndedIterator + Clone + '_ {
        (0..self.len()).map(|index| self.at(index))
    }

    /// Which sections have an external definition, up to the last one that does.
    pub fn externally_defined(&self) -> Vec<bool> {
        let mut sections = Vec::new();
        for symbol in self.iter().filter(|s| s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL) {
            if let Some(at) = usize::try_from(symbol.section_number).ok().and_then(|number| number.checked_sub(1)) {
                sections.resize(sections.len().max(at + 1), false);
                sections[at] = true;
            }
        }
        sections
    }

    pub fn par_iter<'s>(&'s self, par: &bald_par::Par) -> impl IndexedParallelIterator<Item = Symbol> + use<'s, 'a> {
        par.into_iter(0..self.len()).map(|index| self.at(index))
    }

    pub fn index(&self) -> &SymbolIndex {
        let index = self.index.get_or_init(|| SymbolIndex::of(self.iter()));
        debug_assert_eq!(index, &SymbolIndex::of(self.iter()));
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
        if let Table::File(_) = &self.table {
            self.table = Table::Changed(self.iter().collect());
        }
        match &mut self.table {
            Table::Changed(symbols) => symbols,
            Table::File(_) => unreachable!("decoded above"),
        }
    }
}

impl From<Vec<Symbol>> for Symbols<'_> {
    fn from(symbols: Vec<Symbol>) -> Self {
        Self { table: Table::Changed(symbols), index: Default::default(), comdats: None }
    }
}

#[cfg(test)]
mod tests {
    use super::{Records, Symbols};
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, Symbol};

    #[test]
    fn changing_a_symbol_renews_the_index() {
        let mut symbols = Symbols::from(vec![Symbol::placeholder(); 2]);
        assert!(symbols.index().externals.is_empty());
        symbols.change()[1].storage_class = IMAGE_SYM_CLASS_EXTERNAL;
        assert_eq!(symbols.index().externals.iter().map(|external| external.index).collect::<Vec<_>>(), [1]);
    }

    /// `get_inline` has the code of `get` again.
    fn same(symbols: &Symbols) {
        for at in 0..=symbols.len() {
            assert_eq!(format!("{:?}", symbols.get_inline(at)), format!("{:?}", symbols.get(at)));
        }
    }

    #[test]
    fn records_are_symbols_but_for_the_auxiliary_ones() {
        for big in [false, true] {
            let size = if big { 20 } else { 18 };
            let data: Vec<u8> = (0..7 + 70 * size).map(|at| (at * 31 % 251) as u8).collect();
            let mut records = Records::new(&data, 7, 70, big).unwrap();
            assert!(Records::new(&data, 8, 70, big).is_none());
            records.set_auxiliary(63..66);
            let mut symbols = Symbols::indexed(records, Default::default(), Box::default());
            assert_eq!(symbols.run_end(0, 62), 62);
            for end in 63..=66 {
                assert_eq!(symbols.run_end(16, end - 16), 66);
            }
            assert_eq!(symbols.run_end(66, usize::MAX), 70);
            let read: Vec<Symbol> = symbols.iter().collect();
            assert_eq!(read.len(), 70);
            same(&symbols);
            for (at, symbol) in read.iter().enumerate() {
                let start = 7 + at * size;
                if (63..66).contains(&at) {
                    assert_eq!(symbol.name_raw, [0; 8]);
                    assert_eq!((symbol.storage_class, symbol.section_number), (0, 0));
                } else {
                    assert_eq!((symbol.at as usize, &symbol.name_raw[..]), (start, &data[start..start + 8]));
                    assert_eq!(symbol.aux_count, data[start + size - 1]);
                }
            }
            assert!(symbols.get(70).is_none());
            symbols.change()[2].value = 5;
            assert_eq!(symbols.run_end(0, 16), 70);
            same(&symbols);
            assert_eq!((symbols.at(2).value, symbols.at(3).value), (5, read[3].value));
        }
    }
}
