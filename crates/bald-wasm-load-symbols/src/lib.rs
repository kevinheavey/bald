//! The global symbols of each file the archive replay parses.
#![forbid(unsafe_code)]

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
    /// Every recorded symbol, including ones of files started again.
    pub fn all(&self) -> &[Symbol] {
        &self.symbols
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
