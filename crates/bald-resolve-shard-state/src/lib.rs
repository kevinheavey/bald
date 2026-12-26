//! Typed state at the ELF resolution and shard boundaries.
pub mod first_uses;
pub mod tls;
pub mod undefined;
use bald_input_name::NameHashKeys;
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_resolve_occ::{FileOccurrences, OccName, WrappedOccurrence};
use bald_resolve_types::{Global, NameIndex, PositionalHistory, RANK_UNDEF, Shard};
use rustc_hash::FxHashMap;
/// Per-shard phase-2 output, held between `resolve_mid` and
/// `resolve_finish`. Its globals sit in the link's one table already, and
/// every id here is final.
pub struct ShardOut<'link> {
    /// This shard's names, mapped to their final `GlobalId`s.
    pub map: Shard,
    pub errors: Vec<bald_args_diagnostics::ResolveError>,
    pub saw_common: bool,
    pub positional_history: Vec<PositionalHistory>,
    /// Globals left undefined, ascending, gathered while this shard's
    /// globals are still in its worker's cache.
    pub undefined: Vec<GlobalId>,
    /// Defined globals with a TLS definition or reference somewhere,
    /// ascending and deduplicated: the only names whose TLS types can disagree.
    pub tls_candidates: Vec<GlobalId>,
    pub marker: std::marker::PhantomData<Global<'link>>,
}

/// The lists of all shards, each in shard order.
pub struct ShardLists {
    pub positional_history: Vec<PositionalHistory>,
    pub undefined: Vec<GlobalId>,
    pub tls_candidates: Vec<GlobalId>,
    /// A shard saw a COMMON symbol, which may have lost to a later definition.
    pub has_common: bool,
}

impl ShardLists {
    pub fn gather(shards: &[ShardOut<'_>]) -> Self {
        let (mut history, mut undefined, mut tls) = (0, 0, 0);
        for shard in shards {
            history += shard.positional_history.len();
            undefined += shard.undefined.len();
            tls += shard.tls_candidates.len();
        }
        let mut lists = Self {
            positional_history: Vec::with_capacity(history),
            undefined: Vec::with_capacity(undefined),
            tls_candidates: Vec::with_capacity(tls),
            has_common: false,
        };
        for shard in shards {
            lists.add(shard);
        }
        lists
    }

    fn add(&mut self, shard: &ShardOut<'_>) {
        self.positional_history.extend_from_slice(&shard.positional_history);
        self.undefined.extend_from_slice(&shard.undefined);
        self.tls_candidates.extend_from_slice(&shard.tls_candidates);
        self.has_common |= shard.saw_common;
    }
}

/// The names of one shard that nothing defines, ascending. `base` is the
/// number of its first global.
pub fn undefined_globals(globals: &[Global<'_>], base: u32) -> Vec<GlobalId> {
    let mut undefined = Vec::new();
    for (index, global) in globals.iter().enumerate() {
        if global.rank == RANK_UNDEF {
            undefined.push(GlobalId::from_u32(base + index as u32));
        }
    }
    undefined
}

/// Shard-local `PositionalHistory`, recorded before global-table
/// concatenation so an unrebased index cannot escape as a `GlobalId`.
#[derive(Clone, Copy)]
pub enum UnrebasedPositionalHistory {
    Demand { global: ShardGlobalId, file: FileId },
    WeakDefinition { global: ShardGlobalId, file: FileId },
    CommonDefinition { global: ShardGlobalId },
}

impl UnrebasedPositionalHistory {
    pub fn rebase(self, base: u32) -> PositionalHistory {
        match self {
            Self::Demand { global, file } => PositionalHistory::Demand { global: global.rebase(base), file },
            Self::WeakDefinition { global, file } => {
                PositionalHistory::WeakDefinition { global: global.rebase(base), file }
            }
            Self::CommonDefinition { global } => {
                PositionalHistory::CommonDefinition { global: global.rebase(base), copy_alignment: 0 }
            }
        }
    }
}

pub const SHARD_SHIFT: u32 = 28;
pub const LOCAL_MASK: u32 = (1 << SHARD_SHIFT) - 1;

/// Whether every name of a shard has a number in `LOCAL_MASK`.
pub fn numbers_fit(keyed: u32, unkeyed: u32) -> bool {
    let most = LOCAL_MASK + 1;
    keyed <= most && unkeyed <= most - keyed
}

/// Index of a global within one resolution shard, before the shard tables
/// are concatenated into the final global table.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ShardGlobalId(u32);

impl ShardGlobalId {
    #[inline(always)]
    pub const fn from_u32(value: u32) -> Self {
        Self(value)
    }

    #[inline(always)]
    pub const fn get(self) -> u32 {
        self.0
    }

    #[inline(always)]
    pub const fn index(self) -> usize {
        self.0 as usize
    }

    #[inline(always)]
    pub const fn rebase(self, base: u32) -> GlobalId {
        GlobalId::from_u32(base + self.0)
    }
}

const _: [(); 4] = [(); std::mem::size_of::<ShardGlobalId>()];

/// One bit per slot in a shard's initially uninitialized global table.
/// Only the shard's owner reads and updates these bits.
pub struct InitializedGlobals {
    words: Vec<u64>,
    count: usize,
}

impl InitializedGlobals {
    pub fn new(slots: usize) -> Self {
        Self { words: vec![0; slots.div_ceil(64)], count: 0 }
    }

    #[inline(always)]
    fn position(id: ShardGlobalId) -> (usize, u64) {
        (id.index() / 64, 1u64 << (id.index() % 64))
    }

    #[inline(always)]
    pub fn missing(&self, id: ShardGlobalId) -> bool {
        let (word, bit) = Self::position(id);
        self.words[word] & bit == 0
    }

    /// Call once, immediately after the first write to this slot.
    #[inline(always)]
    pub fn mark(&mut self, id: ShardGlobalId) {
        let (word, bit) = Self::position(id);
        self.words[word] |= bit;
        self.count += 1;
    }

    #[inline(always)]
    pub fn count(&self) -> usize {
        self.count
    }
}

/// Concatenated shards awaiting synthetic definitions and undefined binding.
pub struct MergedResolution<'link> {
    pub name_hash_keys: &'link NameHashKeys,
    pub globals: Vec<Global<'link>>,
    pub file_globals: Vec<&'link mut [GlobalId]>,
    pub shards: NameIndex<'link>,
    pub errors: Vec<bald_args_diagnostics::ResolveError>,
    pub positional_history: Vec<PositionalHistory>,
    pub has_common: bool,
    pub undefined: Vec<GlobalId>,
    pub tls_candidates: Vec<GlobalId>,
}

/// Names classified after explicit and dynamic definitions are installed.
#[derive(Default)]
pub struct UndefinedClassification<'link> {
    pub start_stop_defined: Vec<GlobalId>,
    pub strong_dynamic_references: Vec<GlobalId>,
    pub start_stop_renamed: Vec<(&'link [u8], &'link [u8])>,
    pub tls_candidates: Vec<GlobalId>,
    /// Linker definitions whose value is a number, not an address
    /// (`.sizeof.SECNAME`).
    pub absolute_defined: Vec<GlobalId>,
}

/// `--just-symbols` names, values and whether each is absolute, and
/// whether they collide with the link's definitions (GNU ld).
pub type JustSymbols<'a> = (&'a [bald_resolve_defsym::JustSymbol], bool);

/// Recover per-shard provenance once, only when a diagnostic needs it.
#[cold]
#[inline(never)]
pub fn unique_sources<'a>(
    files: &[FileRef<'a>],
    discarded: &[Option<Vec<bool>>],
    per_file: &[FileOccurrences<'_>],
    wrapped: &[Vec<WrappedOccurrence<'a>>],
    shard: usize,
) -> FxHashMap<&'a [u8], &'a str> {
    let mut sources = FxHashMap::default();
    for (file, (obj, (occs, offsets))) in files.iter().zip(per_file).enumerate() {
        for occ in &occs[offsets[shard] as usize..offsets[shard + 1] as usize] {
            let sym = &obj.symbols[occ.sym as usize];
            if sym.binding() != bald_elf_types::STB_GNU_UNIQUE
                || sym.is_undef()
                || sym.is_common()
                || obj
                    .sym_real_section(occ.sym as usize)
                    .is_some_and(|section| discarded[file].as_ref().is_some_and(|mask| mask[section.index()]))
            {
                continue;
            }
            let candidate = match occ.name() {
                OccName::Wrapped { index } => wrapped[file][index].name,
                OccName::Original { .. } => obj.sym_name(sym),
            };
            sources.entry(candidate).or_insert(obj.name);
        }
    }
    sources
}

/// LLD exempts this glibc thunk name from duplicate checks on every target.
pub fn glibc_thunk_duplicate(current: &FileRef<'_>, symbol: usize) -> bool {
    current.sym_name(&current.symbols[symbol]) == b"__x86.get_pc_thunk.bx"
}
