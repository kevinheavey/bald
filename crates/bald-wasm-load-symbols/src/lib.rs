//! The global symbols of each file the archive replay parses.
#![forbid(unsafe_code)]
use hashbrown::HashMap;

/// A global symbol: its name ID, its index in its file and whether it is a
/// definition (otherwise a strong reference).
#[derive(Clone, Copy)]
pub struct Symbol {
    pub id: u32,
    pub index: u32,
    pub definition: bool,
    pub weak: bool,
    /// A definition in a COMDAT group.
    pub grouped: bool,
}
impl Symbol {
    pub fn with_grouped(mut self, grouped: bool) -> Self {
        self.grouped = grouped;
        self
    }
    pub fn with_weak(mut self, weak: bool) -> Self {
        self.weak = weak;
        self
    }
    pub fn new(id: usize, index: usize, definition: bool) -> Self {
        Self { id: id as u32, index: index as u32, definition, weak: false, grouped: false }
    }
}

/// Files' global symbols in one allocation.
#[derive(Default)]
pub struct Symbols {
    symbols: Vec<Symbol>,
    ranges: Vec<(u32, u32)>,
}
impl Symbols {
    pub fn file_count(&self) -> usize {
        self.ranges.len()
    }
    /// Start recording `file`'s symbols again, discarding earlier ones.
    pub fn start(&mut self, file: usize) -> FileSymbols<'_> {
        if self.ranges.len() <= file {
            self.ranges.resize(file + 1, (0, 0));
        }
        let start = self.symbols.len() as u32;
        self.ranges[file] = (start, start);
        FileSymbols { symbols: self, file }
    }
    /// A file's symbols; files never started have none.
    pub fn get(&self, file: usize) -> &[Symbol] {
        let (start, end) = self.ranges.get(file).copied().unwrap_or((0, 0));
        &self.symbols[start as usize..end as usize]
    }
    /// Apply a permutation to definition slots when each name has one winner.
    #[inline(always)]
    pub fn move_definitions(&self, slots: &mut [Option<(&str, (usize, usize))>], order: &[usize]) {
        // Each name has one definition: follow the moved objects' own. Match
        // against the old positions only: a moved slot can equal another
        // object's old position, such as a discarded COMDAT copy at the same
        // symbol index, so collect the moves before applying any.
        let mut moves = Vec::new();
        for (index, &old) in order.iter().enumerate().filter(|(index, old)| index != *old) {
            for symbol in self.get(old).iter() {
                if symbol.definition
                    && let Some(Some((_, definition))) = slots.get(symbol.id as usize)
                    && *definition == (old, symbol.index as usize)
                {
                    moves.push((symbol.id as usize, index));
                }
            }
        }
        for (id, index) in moves {
            if let Some(Some((_, definition))) = slots.get_mut(id) {
                definition.0 = index;
            }
        }
    }
    /// The file and symbol index of each (name ID, file) entry's first
    /// definition, leaving out entries that repeat their name's last one:
    /// each copy of an inline function repeats its entry.
    pub fn first_definitions(&self, entries: &[(usize, usize)]) -> Vec<(usize, usize)> {
        let (mut last, mut index) = (HashMap::new(), DefinitionIndex::default());
        (entries.iter())
            .filter(|&&(id, file)| last.insert(id, file) != Some(file))
            .filter_map(|&(id, file)| Some((file, index.find(self, file, id)?)))
            .collect()
    }
    /// Every recorded symbol, including ones of files started again.
    pub fn all(&self) -> &[Symbol] {
        &self.symbols
    }
}

/// Looks up files' first definitions by name ID.
#[derive(Default)]
struct DefinitionIndex(HashMap<usize, (u32, HashMap<u32, u32>)>);

impl DefinitionIndex {
    /// A few scans of a file cost less than building its index.
    const SCANS: u32 = 32;

    fn find(&mut self, symbols: &Symbols, file: usize, id: usize) -> Option<usize> {
        let mut definitions = symbols.get(file).iter().filter(|symbol| symbol.definition);
        let (asked, index) = self.0.entry(file).or_default();
        *asked = asked.saturating_add(1);
        if *asked <= Self::SCANS {
            return definitions.find(|symbol| symbol.id as usize == id).map(|symbol| symbol.index as usize);
        }
        if *asked == Self::SCANS + 1 {
            definitions.for_each(|symbol| _ = index.entry(symbol.id).or_insert(symbol.index));
        }
        index.get(&(id as u32)).map(|&index| index as usize)
    }
}

/// Records one file's symbols, which stay contiguous because no other
/// file can be recorded meanwhile.
pub struct FileSymbols<'s> {
    symbols: &'s mut Symbols,
    file: usize,
}
impl FileSymbols<'_> {
    pub fn push(&mut self, symbol: Symbol) {
        self.symbols.symbols.push(symbol);
        self.symbols.ranges[self.file].1 = self.symbols.symbols.len() as u32;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file can define a name twice, and references to it do not count.
    #[test]
    fn first_definitions_are_what_a_scan_finds() {
        let mut symbols = Symbols::default();
        for file in 0..3 {
            let mut recorded = symbols.start(file);
            for i in 0..60 {
                recorded.push(Symbol::new((i * 7 + file) % 41, i, (i + file) % 3 != 0));
            }
        }
        // Names met in turns, the third time in the files' reverse order.
        let mut entries: Vec<_> = (0..180).map(|i| (i % 45, i / 45)).collect();
        entries.extend_from_within(..);
        entries.extend((0..180).map(|i| (i % 45, 3 - i / 45)));
        let scan = |&(id, file): &(usize, usize)| {
            let symbol = symbols.get(file).iter().find(|s| s.definition && s.id as usize == id)?;
            Some((file, symbol.index as usize))
        };
        assert_eq!(symbols.first_definitions(&entries), entries.iter().filter_map(scan).collect::<Vec<_>>());
        // Entries of the same name and file in a row are kept once.
        let doubled: Vec<_> = entries.iter().flat_map(|&entry| [entry, entry]).collect();
        assert_eq!(symbols.first_definitions(&doubled), symbols.first_definitions(&entries[..]));
    }

    /// 200,000 copies of functions that one large file defines.
    #[test]
    fn many_copies_of_a_large_files_definitions() {
        let mut symbols = Symbols::default();
        let mut recorded = symbols.start(0);
        (0..200_000).for_each(|i| recorded.push(Symbol::new(i, i, true)));
        let entries: Vec<_> = (0..200_000).rev().map(|id| (id, 0)).collect();
        assert!(symbols.first_definitions(&entries).iter().rev().map(|&(_, index)| index).eq(0..200_000));
    }
}
