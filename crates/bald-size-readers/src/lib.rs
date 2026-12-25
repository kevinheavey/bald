//! What reads the size of a symbol, and must be laid out again when an edit changes that size.
#![forbid(unsafe_code)]

use bald_elf_types::{Arch, R_X86_64_SIZE32, R_X86_64_SIZE64};
use rustc_hash::FxHashMap;

/// Whether an x86-64 relocation gives the size of its symbol.
#[inline]
pub fn reads_size(arch: Arch, kind: u32) -> bool {
    arch == Arch::X86_64 && matches!(kind, R_X86_64_SIZE32 | R_X86_64_SIZE64)
}

/// The names in `defined` whose size is not the one that `before` gives. A name without a size there may have
/// had any.
pub fn resized<'n>(
    defined: impl Iterator<Item = (&'n [u8], u64)>,
    before: impl Fn(&[u8]) -> Option<u64>,
) -> Vec<&'n [u8]> {
    let mut changed = Vec::new();
    for (name, size) in defined {
        if before(name) != Some(size) {
            changed.push(name);
        }
    }
    changed
}

/// Each name with its symbol, or with none if it has several: then it is unknown which one references bind to.
pub fn single<'n, S>(symbols: impl IntoIterator<Item = (&'n [u8], S)>) -> FxHashMap<&'n [u8], Option<S>> {
    let mut found = FxHashMap::default();
    for (name, symbol) in symbols {
        if found.insert(name, Some(symbol)).is_some() {
            found.insert(name, None);
        }
    }
    found
}

/// The tables that name one of `names`, in order. `candidates` gives the entries that may have a name, and
/// `spelled` an entry's own name. `None` if one cannot be read, since it could be any name.
pub fn tables<'n, E: Copy, C: Iterator<Item = (usize, E)>>(
    names: impl Iterator<Item = &'n [u8]>,
    candidates: impl Fn(&[u8]) -> C,
    spelled: impl Fn(usize, E) -> Option<&'n [u8]>,
) -> Option<Vec<usize>> {
    let mut tables = Vec::new();
    for name in names {
        for (table, entry) in candidates(name) {
            if spelled(table, entry)? == name {
                tables.push(table);
            }
        }
    }
    tables.sort_unstable();
    tables.dedup();
    Some(tables)
}
