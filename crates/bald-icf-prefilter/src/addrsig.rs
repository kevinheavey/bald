//! Keep sections with observable addresses distinct during identical code folding.
use bald_elf_types::{SHT_LLVM_ADDRSIG, SHT_SYMTAB};
use bald_input_types::{FileId, FileRef, InputSectionId, ObjectFile};
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering};

/// One bit per input section, including sections defined in another file
/// than the reference that made the address observable.
pub struct MarkedSections {
    starts: Vec<usize>,
    bits: Vec<AtomicU64>,
}

impl MarkedSections {
    /// Reuse a header walk that located each file's first SHT_LLVM_ADDRSIG.
    /// The table may be absent in files that still refer to other files.
    pub fn from_tables(
        par: &bald_par::Par,
        files: &[FileRef<'_>],
        exported: &[InputSectionId],
        table: impl Fn(usize) -> Option<usize> + Sync,
        definition: impl Fn(FileId, usize) -> Option<InputSectionId> + Sync,
    ) -> (Self, Vec<(FileId, usize, u32)>) {
        let mut starts = Vec::with_capacity(files.len());
        let mut slots = 0usize;
        for obj in files {
            starts.push(slots);
            slots += obj.sections.len();
        }
        let significance = Self { starts, bits: (0..slots.div_ceil(64)).map(|_| AtomicU64::new(0)).collect() };
        let stale = par
            .iter(files)
            .enumerate()
            .filter_map(|(fi, obj)| {
                let file = FileId::from_usize_unchecked(fi);
                let mark_symbol = |index| {
                    if let Some(section) = definition(file, index) {
                        significance.mark(section);
                    }
                };
                let table = addrsig_symbols(obj, table(fi));
                if let Addrsig::Symbols(symbols) = table {
                    symbols.into_iter().for_each(mark_symbol);
                    return None;
                }
                // Without a usable table even local symbols mark their definitions.
                // A section that no symbol names stays foldable.
                (1..obj.symbols.len()).for_each(mark_symbol);
                if let Addrsig::Stale(section, link) = table { Some((file, section, link)) } else { None }
            })
            .collect();
        for &section in exported {
            significance.mark(section);
        }
        (significance, stale)
    }

    fn slot(&self, section: InputSectionId) -> usize {
        self.starts[section.file().index()] + section.section().index()
    }
    fn mark(&self, section: InputSectionId) {
        let slot = self.slot(section);
        self.bits[slot / 64].fetch_or(1 << (slot % 64), Ordering::Relaxed);
    }
    /// Whether the section has an observable address.
    #[inline]
    pub fn contains(&self, section: InputSectionId) -> bool {
        let slot = self.slot(section);
        self.bits[slot / 64].load(Ordering::Relaxed) & 1 << (slot % 64) != 0
    }
}

enum Addrsig {
    Symbols(Vec<usize>),
    /// A table whose sh_link (here with its section index) is not the symbol
    /// table: `ld -r` and objcopy keep the section but not its indexes.
    Stale(usize, u32),
    Missing,
}
/// A file's SHT_LLVM_ADDRSIG table. Without a usable one nothing in the file
/// is provably address-insignificant.
fn addrsig_symbols(obj: &ObjectFile, section: Option<usize>) -> Addrsig {
    let Some(idx) = section else {
        return Addrsig::Missing;
    };
    let Some(header) = obj.sections.get(idx).filter(|s| s.sh_type == SHT_LLVM_ADDRSIG) else {
        return Addrsig::Missing;
    };
    let link = header.sh_link;
    if obj.sections.get(link as usize).is_none_or(|symtab| link == 0 || symtab.sh_type != SHT_SYMTAB) {
        return Addrsig::Stale(idx, link);
    }
    let Ok(data) = obj.section_bytes(idx) else {
        return Addrsig::Missing;
    };
    let mut symbols = Vec::new();
    let mut pos = 0usize;
    while pos < data.len() {
        // ULEB128 symbol index.
        let Ok(v) = bald_binary_read::leb128::read_uleb128(data, &mut pos) else {
            return Addrsig::Missing;
        };
        if (v as usize) < obj.symbols.len() {
            symbols.push(v as usize);
        }
    }
    Addrsig::Symbols(symbols)
}
