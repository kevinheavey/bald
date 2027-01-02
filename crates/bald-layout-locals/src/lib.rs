//! Output local symbols in input order. For an ordinary ELF64 link we need
//! only a selection of the input symbols and their final section numbers.
//! The input symbol and the value table stay live until the output is written.
use bald_elf_abi::Sym;
use bald_elf_types::{STT_TLS, plain_binding};
use bald_input_storage::{LinkArena, LinkStorage};
use bald_input_types::{FileRef, SymbolValue};
use std::mem::MaybeUninit;

pub mod collect;
#[cfg(test)]
mod tests;

type Record<'link> = (Sym, &'link [u8]);

/// One output chunk, either supplied by the linker or selected from a file.
#[derive(Clone, Copy)]
pub enum LocalChunk<'link> {
    Full(&'link [Record<'link>]),
    Indexed(&'link Indexed<'link>),
}

#[derive(Clone, Copy)]
struct Row {
    index: u32,
    section: u16,
    name_len: u16,
}
const _: () = assert!(size_of::<Row>() == 8);

/// The input is immutable, including the NUL-terminated names. The value
/// slots are the ones already needed for relocations against local symbols.
#[derive(Clone, Copy)]
pub struct Indexed<'link> {
    symbols: &'link [Sym],
    strtab: &'link [u8],
    values: &'link [SymbolValue],
    rows: &'link [Row],
    name_bytes: usize,
    tls: u64,
    other_mask: u8,
    gnu_unique: bool,
}

impl<'link> Indexed<'link> {
    #[inline(always)]
    fn name(&self, row: &Row, symbol: &Sym) -> &'link [u8] {
        // Long names retain the full input length. Empty names are already
        // filtered out by the local visitor.
        if row.name_len == u16::MAX {
            bald_input_name::c_str(self.strtab, symbol.st_name)
        } else {
            &self.strtab[symbol.st_name as usize..][..usize::from(row.name_len)]
        }
    }

    #[inline(always)]
    fn record(&self, row: &Row) -> Record<'link> {
        let i = row.index as usize;
        let mut sym = self.symbols[i];
        let name = self.name(row, &sym);
        let base = if sym.sym_type() == STT_TLS && !sym.is_abs() { self.tls } else { 0 };
        sym.st_name = 0;
        sym.st_info = plain_binding(sym.st_info, self.gnu_unique);
        sym.st_other &= self.other_mask;
        sym.st_shndx = row.section;
        sym.st_value = self.values[i].resolved_value().wrapping_sub(base);
        (sym, name)
    }

    #[inline]
    pub fn records(&self) -> impl ExactSizeIterator<Item = Record<'link>> {
        self.rows.iter().map(|row| self.record(row))
    }
}

impl<'link> LocalChunk<'link> {
    #[inline]
    pub fn len(self) -> usize {
        match self {
            Self::Full(s) => s.len(),
            Self::Indexed(f) => f.rows.len(),
        }
    }
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn name_bytes(self) -> usize {
        match self {
            Self::Full(s) => s.iter().map(|(_, name)| name.len() + 1).sum(),
            Self::Indexed(f) => f.name_bytes,
        }
    }

    pub fn first(self) -> Option<Record<'link>> {
        match self {
            Self::Full(s) => s.first().copied(),
            Self::Indexed(f) => f.rows.first().map(|row| f.record(row)),
        }
    }

    #[inline(always)]
    pub fn name(self, index: usize) -> Option<&'link [u8]> {
        match self {
            Self::Full(s) => s.get(index).map(|&(_, name)| name),
            Self::Indexed(f) => f.rows.get(index).map(|row| f.name(row, &f.symbols[row.index as usize])),
        }
    }

    pub fn records(self) -> impl Iterator<Item = Record<'link>> {
        let (s, f) = match self {
            Self::Full(s) => (s, None),
            Self::Indexed(f) => (&[][..], Some(f)),
        };
        s.iter().copied().chain(f.into_iter().flat_map(Indexed::records))
    }
}

/// A selection is built while assigning the input symbol values, before
/// the value table can be borrowed for the output writer.
pub struct Selection<'link> {
    rows: &'link mut [MaybeUninit<Row>],
    written: usize,
    bytes: usize,
}

impl<'link> Selection<'link> {
    pub fn new(arena: &mut LinkArena<'_, 'link>, capacity: usize) -> Self {
        Self { rows: arena.slice_uninit(capacity), written: 0, bytes: 0 }
    }

    #[inline(always)]
    pub fn push(
        &mut self,
        storage: &'link LinkStorage,
        index: u32,
        section: u16,
        len: usize,
        rest: impl FnOnce() -> usize,
    ) {
        if self.written == self.rows.len() {
            let grown = storage.slice_uninit(self.written + rest());
            grown[..self.written].copy_from_slice(self.rows);
            self.rows = grown;
        }
        let name_len = u16::try_from(len).unwrap_or(u16::MAX);
        self.rows[self.written].write(Row { index, section, name_len });
        self.written += 1;
        self.bytes += len + 1;
    }

    pub fn finish(
        self,
        storage: &'link LinkStorage,
        file: FileRef<'link>,
        values: &'link [SymbolValue],
        tls: u64,
        other_mask: u8,
        gnu_unique: bool,
    ) -> LocalChunk<'link> {
        if self.written == 0 {
            return LocalChunk::Full(&[]);
        }
        // SAFETY: push increments written only after initializing the row,
        // and copies every written element whenever the buffer grows.
        let rows = unsafe { self.rows[..self.written].assume_init_ref() };
        let chunk = Indexed {
            symbols: file.symbols,
            strtab: file.strtab,
            values,
            rows,
            name_bytes: self.bytes,
            tls,
            gnu_unique,
            other_mask,
        };
        LocalChunk::Indexed(&storage.copy_slice(&[chunk])[0])
    }
}
