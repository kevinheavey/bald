//! Phase-1 global-symbol occurrences: what resolution walks per shard.
use bald_input_types::NAME_SHARDS;
use std::sync::atomic::{AtomicU32, Ordering};

/// One global-symbol occurrence from phase 1: symbol index, final (post
/// --wrap) name length, and keyed identity. Its deterministic route is already
/// represented by which shard slice owns the entry, so it is not stored.
pub struct Occ {
    pub sym: u32,
    /// Name byte length; the slice itself is rebuilt from the symbol's
    /// strtab offset in phase 2 (16-byte entries instead of 40 — these
    /// tables are fresh arena pages, and pages are faults).
    name_len: OccNameLength,
    /// Keyed identity for an original name, or the direct side-table index
    /// for a wrapped name. The private discriminant above controls access.
    identity_or_wrapped: u64,
    /// The name's archive-name table key (zero: none), from phase 1.
    key: u32,
    /// The shard-local number resolution's first pass gives the name.
    local: AtomicU32,
}

/// Input parsing rejects string tables large enough to produce `u32::MAX`,
/// so that otherwise-unreachable value denotes a --wrap side-table name.
/// Keeping the encoding private keeps it from escaping as a section or
/// symbol index, and keeps the 16-byte occurrence record.
#[repr(transparent)]
#[derive(Clone, Copy)]
struct OccNameLength(u32);

impl OccNameLength {
    const WRAPPED: Self = Self(u32::MAX);

    #[inline(always)]
    const fn original(length: u32) -> Self {
        debug_assert!(length != u32::MAX);
        Self(length)
    }

    #[inline(always)]
    const fn original_len(self) -> Option<usize> {
        if self.0 == Self::WRAPPED.0 { None } else { Some(self.0 as usize) }
    }
}

#[derive(Clone, Copy)]
pub enum OccName {
    Original { len: usize, confirm: u64 },
    Wrapped { index: usize },
}

impl Occ {
    #[inline(always)]
    pub const fn original(sym: u32, name_len: u32, confirm: u64, key: u32) -> Self {
        Self { sym, name_len: OccNameLength::original(name_len), identity_or_wrapped: confirm, key, local: AtomicU32::new(0) }
    }

    #[inline]
    pub const fn wrapped(sym: u32, index: u32, key: u32) -> Self {
        Self { sym, name_len: OccNameLength::WRAPPED, identity_or_wrapped: index as u64, key, local: AtomicU32::new(0) }
    }

    /// The name's archive-name table key, or zero.
    #[inline(always)]
    pub fn key(&self) -> u32 {
        self.key
    }

    /// The shard-local number `set_local` recorded.
    #[inline(always)]
    pub fn local(&self) -> u32 {
        self.local.load(Ordering::Relaxed)
    }

    /// Record the name's shard-local number; the shard owning the name
    /// alone writes it.
    #[inline(always)]
    pub fn set_local(&self, local: u32) {
        self.local.store(local, Ordering::Relaxed);
    }

    #[inline]
    pub fn name(&self) -> OccName {
        match self.name_len.original_len() {
            Some(len) => OccName::Original { len, confirm: self.identity_or_wrapped },
            None => OccName::Wrapped { index: self.identity_or_wrapped as usize },
        }
    }
}

const _: [(); 24] = [(); std::mem::size_of::<Occ>()];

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
