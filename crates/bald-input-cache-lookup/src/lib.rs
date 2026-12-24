//! When the tables that a cache kept for an object may stand for the object
//! that this link read.

#![forbid(unsafe_code)]

use bald_input_cache_format::{EntryView, Key};
use bald_input_types::GsymMeta;

/// What the cached tables of an object depend on, as this link read it.
pub struct Object {
    pub size: u64,
    pub count: usize,
    pub first_global: usize,
    pub strtab_len: u64,
    pub symtab_hash: u64,
}

/// Whether the entry is about this very object.
#[inline(always)]
pub fn belongs(e: &EntryView<'_>, key: &Key<'_>, object: &Object) -> bool {
    e.size == object.size
        && e.mtime_ns == key.mtime_ns
        // Size and mtime survive `cp -p`, `rsync -a` and `tar x` over an
        // edited file; the stamp (inode and ctime) does not. The tables are
        // derived from bytes the hash does not cover (string table,
        // relocations, merge sections), so a moved stamp is a miss.
        && e.stamp == key.stamp
        && e.nsyms as usize == object.count
        && e.first_global as usize == object.first_global
        && e.strtab_len == object.strtab_len
        && e.symtab_hash == object.symtab_hash
}

/// Whether every cached name length stays inside the string table, as the
/// symbol-table walks that slice names by them without a check assume.
pub fn names_in_bounds<T>(globals: &[GsymMeta], symbols: &[T], name: impl Fn(&T) -> u32, strtab_len: usize) -> bool {
    globals.len() == symbols.len()
        && globals.iter().zip(symbols).all(|(meta, symbol)| {
            meta.len == 0 || (name(symbol) as usize).saturating_add(meta.len as usize) < strtab_len
        })
}
