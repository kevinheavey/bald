//! Phase-1 global-symbol occurrences: what resolution walks per shard.
use bald_input_types::{FileRef, GsymMeta, NAME_SHARDS};
use bald_parallel_write::prefetch_read;
use std::sync::atomic::{AtomicU64, Ordering};

/// One global-symbol occurrence from phase 1: symbol index, final (post
/// --wrap) name length, and keyed identity. Its deterministic route is already
/// represented by which shard slice owns the entry, so it is not stored.
#[derive(bytemuck::Zeroable)]
pub struct Occ {
    pub sym: u32,
    /// Name byte length; the slice itself is rebuilt from the symbol's
    /// strtab offset in phase 2 (16-byte entries instead of 40 — these
    /// tables are fresh arena pages, and pages are faults).
    name_len: OccNameLength,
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

/// The name's length in the low 31 bits, `WRAPPED` there for a --wrap
/// side-table name (checked before the parallel scatter), and
/// in the top bit whether the name has an archive-name table key (phase 1
/// writes the key to the occurrence's global slot). Keeping the encoding
/// private keeps it from escaping as a section or symbol index, and keeps
/// the 16-byte occurrence record.
#[repr(transparent)]
#[derive(Clone, Copy, bytemuck::Zeroable)]
struct OccNameLength(u32);

impl OccNameLength {
    const WRAPPED: u32 = u32::MAX >> 1;
    const KEYED: u32 = 1 << 31;

    #[inline(always)]
    const fn new(length: u32, keyed: bool) -> Self {
        debug_assert!(length <= Self::WRAPPED);
        Self(length | if keyed { Self::KEYED } else { 0 })
    }

    #[inline(always)]
    const fn original_len(self) -> Option<usize> {
        let length = self.0 & !Self::KEYED;
        if length == Self::WRAPPED { None } else { Some(length as usize) }
    }
}

/// An original name ends before the NUL in its input string table.
/// Only a large table can have a name that collides with the side-table
/// marker. Check the actual metadata in that case, allowing large tables
/// with short names.
#[inline]
pub fn original_lengths_fit(strtab_len: usize, globals: &[GsymMeta]) -> bool {
    if strtab_len <= OccNameLength::WRAPPED as usize {
        return true;
    }
    for row in globals {
        if row.len >= OccNameLength::WRAPPED {
            return false;
        }
    }
    true
}

#[derive(Clone, Copy)]
pub enum OccName {
    Original { len: usize, confirm: u64 },
    Wrapped { index: usize },
}

impl Occ {
    #[inline(always)]
    pub const fn original(sym: u32, name_len: u32, confirm: u64, keyed: bool) -> Self {
        debug_assert!(name_len < OccNameLength::WRAPPED);
        Self { sym, name_len: OccNameLength::new(name_len, keyed), identity_or_wrapped: AtomicU64::new(confirm) }
    }

    #[inline]
    pub const fn wrapped(sym: u32, index: u32, keyed: bool) -> Self {
        Self {
            sym,
            name_len: OccNameLength::new(OccNameLength::WRAPPED, keyed),
            identity_or_wrapped: AtomicU64::new(index as u64),
        }
    }

    /// Whether the name has an archive-name table key (in its global slot).
    #[inline(always)]
    pub fn keyed(&self) -> bool {
        self.name_len.0 & OccNameLength::KEYED != 0
    }

    /// Record the name's shard-local number in place of its confirm hash;
    /// the shard owning the name alone writes it. `name` then reports a
    /// meaningless confirm (a wrapped name keeps its index).
    #[inline(always)]
    pub fn set_local(&self, local: u32) {
        let kept = if self.name_len.original_len().is_none() {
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
        match self.name_len.original_len() {
            Some(len) => OccName::Original { len, confirm: self.identity_or_wrapped.load(Ordering::Relaxed) },
            None => OccName::Wrapped { index: self.identity_or_wrapped.load(Ordering::Relaxed) as u32 as usize },
        }
    }
}

const _: [(); 16] = [(); std::mem::size_of::<Occ>()];

/// The shared occurrence array and this file's start and end in each shard.
/// Consecutive files in a batch share a boundary row.
pub type FileOccurrences<'link> = (&'link [Occ], &'link [u32; NAME_SHARDS + 1], &'link [u32; NAME_SHARDS + 1]);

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
        let Some((occs, starts, ends)) = self.per_file.get(file) else {
            self.file = self.per_file.len();
            return false;
        };
        self.file = file;
        self.rest = occs.get(starts[self.shard] as usize..ends[self.shard] as usize).unwrap_or(&[]);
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
            if let Some(sym) = cursor.files[file].symbols.get(occ.sym as usize) {
                prefetch_read(sym);
            }
        }
    }

    #[inline(never)]
    fn prefetch_files(cursor: &Cursor<'a, 'link>, file: usize) {
        let s = cursor.shard;
        if let Some((_, far, _)) = cursor.per_file.get(file + FILE_AHEAD) {
            prefetch_read(&far[s]);
        }
        let near = file + FILE_AHEAD / 2;
        if let Some((occs, offsets, _)) = cursor.per_file.get(near)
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
    use super::{GsymMeta, Occ, OccName, OccNameLength, original_lengths_fit};

    #[test]
    fn check_individual_lengths_only_when_a_name_could_reach_the_marker() {
        let marker = OccNameLength::WRAPPED;
        let row = |len| GsymMeta { len, flags: 0, h: 0, c: 0 };
        let big = marker as usize + 2;
        let short = [row(0), row(marker - 1), row(7)];
        assert!(original_lengths_fit(marker as usize, &short));
        assert!(original_lengths_fit(big, &short));
        assert!(original_lengths_fit(usize::MAX, &[]));
        for len in [marker, marker + 1, u32::MAX] {
            for i in 0..short.len() {
                let mut names = short;
                names[i] = row(len);
                assert!(!original_lengths_fit(usize::MAX, &names));
            }
        }
    }

    #[test]
    fn numbering_preserves_the_key_and_side_index_at_the_encoding_limits() {
        let longest = OccNameLength::WRAPPED - 1;
        for keyed in [false, true] {
            for id in [0, 1, (1 << 28) - 1, u32::MAX] {
                let original = Occ::original(17, longest, u64::MAX, keyed);
                assert!(
                    matches!(original.name(), OccName::Original { len, confirm: u64::MAX } if len == longest as usize)
                );
                original.set_local(id);
                assert_eq!(original.keyed(), keyed);
                assert_eq!(original.local(), id);
                assert_eq!(original.sym, 17);

                let wrapped = Occ::wrapped(23, u32::MAX, keyed);
                wrapped.set_local(id);
                assert!(matches!(wrapped.name(), OccName::Wrapped { index } if index == u32::MAX as usize));
                assert_eq!(wrapped.keyed(), keyed);
                assert_eq!(wrapped.local(), id);
                assert_eq!(wrapped.sym, 23);
            }
        }
    }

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
