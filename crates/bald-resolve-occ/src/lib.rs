//! Phase-1 global-symbol occurrences: what resolution walks per shard.
use bald_input_types::{FileRef, NAME_SHARDS};
use bald_parallel_write::prefetch_read;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

/// One global-symbol occurrence from phase 1: symbol index, final (post
/// --wrap) name length, and keyed identity. Its deterministic route is already
/// represented by which shard slice owns the entry, so it is not stored.
pub struct Occ {
    /// The symbol's global row: its index minus its file's `first_global`.
    pub row: u32,
    /// Name byte length; the slice itself is rebuilt from the symbol's
    /// strtab offset in phase 2 (16-byte entries instead of 40 — these
    /// tables are fresh arena pages, and pages are faults).
    name_len: AtomicU32,
    /// Keyed identity for an original name, or the direct side-table index
    /// for a wrapped name. The private discriminant above controls access.
    /// Until numbering: an original name's confirm hash, or a wrapped
    /// name's side-table index (low half). Numbering then stores the name's
    /// shard-local number in its place (high half for a wrapped name).
    identity_or_wrapped: AtomicU64,
}

/// A global slot's mark for an archive-name table key, which phase 1 writes
/// before resolution numbers the slot's name (keys stay below it).
pub const KEYED: u32 = 1 << 31;

/// The name's length in the low 28 bits, `WRAPPED` there for a --wrap
/// side-table name (input parsing rejects string tables that large); in
/// bits 28-30 the row's [`RowKind`] when the builder recorded one; and in
/// the top bit whether the name has an archive-name table key (phase 1
/// writes the key to the occurrence's global slot). Keeping the encoding
/// private keeps it from escaping as a section or symbol index, and keeps
/// the 16-byte occurrence record.
#[repr(transparent)]
#[derive(Clone, Copy)]
struct OccNameLength(u32);

impl OccNameLength {
    const WRAPPED: u32 = (1 << 28) - 1;
    const KEYED: u32 = 1 << 31;
    const KIND_SHIFT: u32 = 28;

    #[inline(always)]
    const fn new(length: u32, keyed: bool) -> Self {
        debug_assert!(length <= Self::WRAPPED);
        Self(length | if keyed { Self::KEYED } else { 0 })
    }

    #[inline(always)]
    const fn original_len(self) -> Option<usize> {
        let length = self.0 & Self::WRAPPED;
        if length == Self::WRAPPED { None } else { Some(length as usize) }
    }
}

/// What a row is, as one-pass selection reads it: recorded in the
/// occurrence by the builder that knows the row (zero otherwise).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum RowKind {
    /// Anything selection ignores: a weak or register reference, or a row
    /// no builder classified.
    Other = 0,
    /// A definition: an archive member's, or an object's in a section.
    Definition = 1,
    /// An object's tentative (COMMON) definition.
    Common = 2,
    /// A strong reference.
    Reference = 3,
    /// A strong reference with hidden or protected visibility.
    HiddenReference = 4,
    /// A weak reference with hidden or protected visibility.
    HiddenWeakReference = 5,
}

impl RowKind {
    const ALL: [Self; 6] = [
        Self::Other,
        Self::Definition,
        Self::Common,
        Self::Reference,
        Self::HiddenReference,
        Self::HiddenWeakReference,
    ];
}

#[derive(Clone, Copy)]
pub enum OccName {
    Original { len: usize, confirm: u64 },
    Wrapped { index: usize },
}

impl Occ {
    #[inline(always)]
    pub const fn original(row: u32, name_len: u32, confirm: u64, keyed: bool) -> Self {
        assert!(name_len < OccNameLength::WRAPPED, "symbol name longer than 256 MiB");
        Self {
            row,
            name_len: AtomicU32::new(OccNameLength::new(name_len, keyed).0),
            identity_or_wrapped: AtomicU64::new(confirm),
        }
    }

    #[inline]
    pub const fn wrapped(row: u32, index: u32, keyed: bool) -> Self {
        Self {
            row,
            name_len: AtomicU32::new(OccNameLength::new(OccNameLength::WRAPPED, keyed).0),
            identity_or_wrapped: AtomicU64::new(index as u64),
        }
    }

    /// An original name's occurrence with its row's kind; names are
    /// shorter than 2^28 bytes (longer ones panic, as in `original`).
    #[inline(always)]
    pub const fn classified(row: u32, name_len: u32, confirm: u64, kind: RowKind, keyed: bool) -> Self {
        assert!(name_len < OccNameLength::WRAPPED, "symbol name longer than 256 MiB");
        let keyed = if keyed { OccNameLength::KEYED } else { 0 };
        Self {
            row,
            name_len: AtomicU32::new(name_len | (kind as u32) << OccNameLength::KIND_SHIFT | keyed),
            identity_or_wrapped: AtomicU64::new(confirm),
        }
    }

    /// The kind `classified` recorded.
    #[inline(always)]
    pub fn kind(&self) -> RowKind {
        let kind = (self.length().0 >> OccNameLength::KIND_SHIFT) & 7;
        RowKind::ALL.get(kind as usize).copied().unwrap_or(RowKind::Other)
    }

    /// Whether the name has an archive-name table key (in its global slot).
    #[inline(always)]
    pub fn keyed(&self) -> bool {
        self.length().0 & OccNameLength::KEYED != 0
    }

    /// Mark the name keyed: its key is in the occurrence's global slot. The
    /// file's phase-1 owner alone writes it, before numbering reads it.
    #[inline(always)]
    pub fn set_keyed(&self) {
        self.name_len.fetch_or(OccNameLength::KEYED, Ordering::Relaxed);
    }

    #[inline(always)]
    fn length(&self) -> OccNameLength {
        OccNameLength(self.name_len.load(Ordering::Relaxed))
    }

    /// Record the name's shard-local number in place of its confirm hash;
    /// the shard owning the name alone writes it. `name` then reports a
    /// meaningless confirm (a wrapped name keeps its index).
    #[inline(always)]
    pub fn set_local(&self, local: u32) {
        let kept = if self.length().original_len().is_none() {
            self.identity_or_wrapped.load(Ordering::Relaxed) & u64::from(u32::MAX)
        } else {
            0
        };
        self.identity_or_wrapped.store(kept | u64::from(local) << 32, Ordering::Relaxed);
    }

    /// The shard-local number `set_local` recorded.
    #[inline(always)]
    pub fn local(&self) -> u32 {
        (self.identity_or_wrapped.load(Ordering::Relaxed) >> 32) as u32
    }

    #[inline]
    pub fn name(&self) -> OccName {
        match self.length().original_len() {
            Some(len) => OccName::Original { len, confirm: self.identity_or_wrapped.load(Ordering::Relaxed) },
            None => OccName::Wrapped { index: self.identity_or_wrapped.load(Ordering::Relaxed) as u32 as usize },
        }
    }
}

const _: [(); 16] = [(); std::mem::size_of::<Occ>()];

pub type FileOccurrences<'link> = (&'link [Occ], &'link [u32; NAME_SHARDS + 1]);

/// Ordinary occurrences rebuild their name from the input string table;
/// wrapped names live in retained storage, so they carry the slice and
/// its recomputed routing keys here.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct WrappedOccurrence<'link> {
    pub sym: u32,
    pub name: &'link [u8],
    pub hash: u64,
    pub confirm: u64,
}

const _: [(); size_of::<WrappedOccurrence<'static>>()] = [(); size_of::<(u32, &'static [u8], u64, u64)>()];

/// Occurrences ahead of the resolving walk whose symbol records are fetched.
const SYMBOL_AHEAD: usize = 16;
/// Files ahead whose occurrence-offset row is fetched; the first occurrence
/// and the symbol-table header are fetched half as far ahead.
const FILE_AHEAD: usize = 8;

/// A second walk over one shard's occurrences, kept a fixed distance ahead
/// of the memory-latency-bound resolving walk, prefetching the symbol
/// records, occurrence slices and COMDAT flags it will read. Only large
/// links run it (`prefetch_ahead`).
struct Cursor<'a, 'link> {
    files: &'a [FileRef<'link>],
    per_file: &'a [FileOccurrences<'link>],
    shard: usize,
    /// The file `rest` belongs to (`usize::MAX` before the first).
    file: usize,
    rest: &'a [Occ],
}

impl<'a, 'link> Cursor<'a, 'link> {
    fn new(files: &'a [FileRef<'link>], per_file: &'a [FileOccurrences<'link>], shard: usize) -> Self {
        Self { files, per_file, shard, file: usize::MAX, rest: &[] }
    }

    /// The next occurrence and its file, or `None` past the last.
    #[inline(always)]
    fn next(&mut self) -> Option<(usize, &'a Occ)> {
        loop {
            if let Some((occ, rest)) = self.rest.split_first() {
                self.rest = rest;
                return Some((self.file, occ));
            }
            if !self.next_file() {
                return None;
            }
        }
    }

    #[inline(never)]
    fn next_file(&mut self) -> bool {
        let file = self.file.wrapping_add(1);
        let Some((occs, offsets)) = self.per_file.get(file) else {
            self.file = self.per_file.len();
            return false;
        };
        self.file = file;
        self.rest = occs.get(offsets[self.shard] as usize..offsets[self.shard + 1] as usize).unwrap_or(&[]);
        true
    }
}

pub struct Lookahead<'a, 'link> {
    symbols: Cursor<'a, 'link>,
}

impl<'a, 'link> Lookahead<'a, 'link> {
    pub fn new(files: &'a [FileRef<'link>], per_file: &'a [FileOccurrences<'link>], shard: usize) -> Self {
        let mut ahead = Self { symbols: Cursor::new(files, per_file, shard) };
        for _ in 0..SYMBOL_AHEAD {
            ahead.step();
        }
        ahead
    }

    #[inline(always)]
    pub fn step(&mut self) {
        let cursor = &mut self.symbols;
        let before = cursor.file;
        if let Some((file, occ)) = cursor.next() {
            if file != before {
                Self::prefetch_files(cursor, file);
            }
            let object = &cursor.files[file];
            if let Some(sym) = object.symbols.get(object.first_global + occ.row as usize) {
                prefetch_read(sym);
            }
        }
    }

    #[inline(never)]
    fn prefetch_files(cursor: &Cursor<'a, 'link>, file: usize) {
        let s = cursor.shard;
        if let Some((_, far)) = cursor.per_file.get(file + FILE_AHEAD) {
            prefetch_read(&far[s]);
        }
        let near = file + FILE_AHEAD / 2;
        if let Some((occs, offsets)) = cursor.per_file.get(near)
            && let Some(first) = occs.get(offsets[s] as usize)
        {
            prefetch_read(first);
        }
        if let Some(object) = cursor.files.get(near) {
            prefetch_read(&object.symbols);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Occ, OccName};

    #[test]
    fn occurrence_name_state_round_trips_without_growing_the_record() {
        let occurrence = Occ::original(3, 17, 23, true);
        assert!(matches!(occurrence.name(), OccName::Original { len: 17, confirm: 23 }));
        assert!(occurrence.keyed());
        occurrence.set_local(9);
        assert_eq!(occurrence.local(), 9);
        let wrapped = Occ::wrapped(3, 7, false);
        assert!(!wrapped.keyed());
        wrapped.set_local(11);
        assert!(matches!(wrapped.name(), OccName::Wrapped { index: 7 }));
        assert_eq!(wrapped.local(), 11);
    }
}
