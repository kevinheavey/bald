//! Parallel final ELF symbol resolution.
use anyhow::{Result, bail};
use bald_cardinality::Cardinality;
use bald_elf_types::{SHF_TLS, STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_error::implementation::{integer_context as int_context, integer_context_message as int_context_message};
use bald_input_name::NameHashKeys;
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId};
use bald_parallel_write::{SharedMut, assume_init_prefix, prefetch_ahead, prefetch_read};
use bald_resolve_shard_state::undefined::{Declaration, UndefinedTypes};
use bald_resolve_shard_state::{LOCAL_MASK, ShardGlobalId, ShardOut, UnrebasedPositionalHistory};
use bald_resolve_occ::{FileOccurrences, Occ, OccName, WrappedOccurrence};
use bald_resolve_types::{
    Definition, Global, NSHARDS, RANK_COMMON, RANK_STRONG, RANK_UNDEF, RANK_WEAK, Shard,
    ShardEntry, StrongReference, TLS_PLAIN_REFERENCE, TLS_REFERENCE, UniqueState, merge_visibility,
    name_confirm, name_hash, shard_of_hash,
};
use bald_wrap_rename::build_wrap_rename_mode;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU8, AtomicU32, Ordering};
pub struct Phase1<'link> {
    per_file: Vec<FileOccurrences<'link>>,
    wrapped: Vec<Vec<WrappedOccurrence<'link>>>,
    distinct: Option<[usize; NSHARDS]>,
    real_bindings: rustc_hash::FxHashMap<Vec<u8>, bool>,
}
const SKETCH_REGISTERS: usize = 512;
struct NameSketches(Box<[AtomicU8]>);
impl NameSketches {
    fn new() -> Self {
        Self((0..NSHARDS * SKETCH_REGISTERS).map(|_| AtomicU8::new(0)).collect())
    }
    #[inline]
    fn insert(&self, shard: usize, confirm: u64) {
        let (index, value) = Cardinality::register_of(confirm);
        let register = &self.0[shard * SKETCH_REGISTERS + index];
        if register.load(Ordering::Relaxed) < value {
            register.fetch_max(value, Ordering::Relaxed);
        }
    }
    fn estimates(&self) -> [usize; NSHARDS] {
        std::array::from_fn(|shard| {
            let registers = &self.0[shard * SKETCH_REGISTERS..][..SKETCH_REGISTERS];
            Cardinality::from_registers(std::array::from_fn(|i| registers[i].load(Ordering::Relaxed))).capacity()
        })
    }
}
/// Each file's occurrences are counting-sorted by shard into a single
/// slice, with `offsets[s]..offsets[s+1]` delimiting shard `s`'s bucket.
/// Occurrences stay in symbol order within a bucket and shards visit files
/// in command-line order, so the resolution outcome is bit-for-bit
/// identical to a single-list scan.
pub fn resolve_phase1<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    wrap: &[String],
    lld: bool,
) -> Result<Phase1<'link>> {
    let xt = std::time::Instant::now();
    let name_hash_keys = storage.name_hash().keys();
    // --wrap redirects undefined references only: `sym` -> `__wrap_sym`,
    // `__real_sym` -> `sym`. LinkStorage retains the derived names for the
    // symbol-name lifetime.
    let wrap_rename = build_wrap_rename_mode(storage, wrap, lld);
    // Sampled candidates only: the exact lookup below confirms the name.
    let renamed = bald_name_routes::Routes::new(wrap_rename.iter().map(|(name, _)| (*name, 0)));
    // Establish representation bounds before the parallel counting/scatter.
    u32::try_from(files.len()).map_err(|e| int_context(e, "regular input-file count exceeds u32"))?;
    let mut occurrences = 0usize;
    for obj in files {
        u32::try_from(obj.symbols.len()).map_err(|conversion_error| {
            int_context_message(conversion_error, format!("{}: symbol count exceeds u32", obj.name))
        })?;
        let global_count = obj.symbols.len() - obj.first_global.min(obj.symbols.len());
        if obj.gsym_meta_all().len() != global_count {
            bail!("{}: global-symbol metadata count is inconsistent", obj.name);
        }
        occurrences += global_count;
    }
    // Extraction's archive-name table, kept for the link, and the keys its
    // final selection resolved each lazy member's global rows to. Every
    // occurrence of a name the table holds carries the name's key: rows
    // without one probe the table here, per file and in parallel.
    let table = name_table(storage);
    let key_bound = table.map_or(0, bald_resolve_lazy_table::LazyTable::name_key_bound);
    let file_keys = storage
        .name_keys(files.iter().map(|obj| (obj.gsym_meta.as_ptr() as usize, obj.gsym_meta.len())))
        .filter(|&(bound, _)| bound == key_bound)
        .map_or_else(Vec::new, |(_, keys)| keys);
    let file_keys = &file_keys;
    let key_of = |keys: Option<&[usize]>, row: usize, (hash, confirm, len): (u64, u64, usize)| -> u32 {
        // An empty name is never keyed, so its occurrences agree.
        if len == 0 {
            return 0;
        }
        if let Some(key) = keys.map(|keys| keys[row] >> 2).filter(|&key| key != 0) {
            return key as u32;
        }
        table.and_then(|table| table.entry(hash, confirm, len)).map_or(0, |entry| entry.key() as u32)
    };
    let sketches = bald_performance_policy::symbols::PRODUCTION.sketch_shard_names(occurrences).then(NameSketches::new);
    let sketches = sketches.as_ref();
    let collect_occurrences = |(file_idx, obj): (usize, &FileRef<'link>)| {
        let keys = file_keys.get(file_idx).copied().flatten();
        storage.with_arena(|arena| {
            let fg = obj.first_global.min(obj.symbols.len());
            let n = obj.symbols.len() - fg;
            let metas = obj.gsym_meta_all();
            if wrap_rename.is_empty() {
                let mut counts = [0u32; NSHARDS];
                if let Some(sketches) = sketches {
                    for m in metas {
                        let shard = shard_of_hash(m.h);
                        counts[shard] += 1;
                        sketches.insert(shard, m.c);
                    }
                } else {
                    for m in metas {
                        counts[shard_of_hash(m.h)] += 1;
                    }
                }
                let offsets = shard_offsets(&counts);
                let mut cursor = offsets;
                let sorted = arena.slice_sparse_prefault::<Occ>(n);
                for (i, m) in metas.iter().enumerate() {
                    let p = cursor[shard_of_hash(m.h)] as usize;
                    cursor[shard_of_hash(m.h)] += 1;
                    let key = key_of(keys, i, (m.h, m.c, m.len as usize));
                    sorted[p].write(Occ::original((fg + i) as u32, m.len, m.c, key));
                }
                // SAFETY: the per-shard counts partition `0..n`, and the
                // second metadata walk advances one matching cursor per row.
                let sorted = unsafe { assume_init_prefix(sorted, sorted.len()) };
                // SAFETY: metadata teardown drops owned containers without reading borrowed input.
                return ((sorted, &*unsafe { arena.boxed_borrowed(offsets) }), Vec::new());
            }
            // --wrap is the only case whose final route differs from the
            // parse-time metadata. Record just those exceptional rows while
            // counting; the ordinary rows still scatter directly from
            // `metas`, so this path also needs no all-symbol scratch table.
            let mut wrapped = Vec::new();
            let mut counts = [0u32; NSHARDS];
            for (i, m) in metas.iter().enumerate() {
                let sym_idx = fg + i;
                let mut hash = m.h;
                let mut confirm = m.c;
                // The parse-time length and route sample reject nearly every
                // name before its symbol or strtab line is read.
                if m.len != 0 && renamed.sampled(m.len, m.h) && obj.symbols[sym_idx].is_undef() {
                    let sym = &obj.symbols[sym_idx];
                    // SAFETY: a non-zero `m.len` means `c_str_hash2` bounded the NUL
                    // scan inside the immutable `strtab`. A zero length (out of range)
                    // is skipped; no `--wrap` name is empty.
                    let name = unsafe {
                        obj.strtab.get_unchecked(sym.st_name as usize..sym.st_name as usize + m.len as usize)
                    };
                    if let Some(&renamed) = wrap_rename.get(name) {
                        hash = name_hash(renamed);
                        confirm = name_confirm(name_hash_keys, renamed);
                        wrapped.push(WrappedOccurrence { sym: sym_idx as u32, name: renamed, hash, confirm });
                    }
                }
                counts[shard_of_hash(hash)] += 1;
                if let Some(sketches) = sketches {
                    sketches.insert(shard_of_hash(hash), confirm);
                }
            }
            let offsets = shard_offsets(&counts);
            let mut cursor = offsets;
            let sorted = arena.slice_sparse_prefault::<Occ>(n);
            let mut next_wrapped = wrapped.iter().enumerate().peekable();
            for (i, m) in metas.iter().enumerate() {
                let sym = (fg + i) as u32;
                let (occ, hash) = match next_wrapped.peek().copied() {
                    Some((wrapped_index, wrapped)) if wrapped.sym == sym => {
                        // `peek` just proved that advancing yields this row.
                        let _ = next_wrapped.next();
                        let key = key_of(None, 0, (wrapped.hash, wrapped.confirm, wrapped.name.len()));
                        (Occ::wrapped(sym, wrapped_index as u32, key), wrapped.hash)
                    }
                    _ => (Occ::original(sym, m.len, m.c, key_of(keys, i, (m.h, m.c, m.len as usize))), m.h),
                };
                let p = cursor[shard_of_hash(hash)] as usize;
                cursor[shard_of_hash(hash)] += 1;
                sorted[p].write(occ);
            }
            // SAFETY: the per-shard counts partition `0..n`, and every
            // metadata row advances exactly one matching cursor.
            let sorted = unsafe { assume_init_prefix(sorted, sorted.len()) };
            // SAFETY: metadata teardown drops owned containers without reading borrowed input.
            ((sorted, &*unsafe { arena.boxed_borrowed(offsets) }), wrapped)
        })
    };
    let per_file: Vec<_> = if rayon::current_num_threads() == 1 {
        files.iter().enumerate().map(collect_occurrences).collect()
    } else {
        files.par_iter().enumerate().map(collect_occurrences).collect()
    };
    let (per_file, wrapped): (Vec<_>, Vec<Vec<WrappedOccurrence>>) = per_file.into_iter().unzip();
    // Every undefined `__real_` spelling of a wrapped name was renamed above.
    let originals: rustc_hash::FxHashSet<&[u8]> = wrap.iter().map(|name| name.as_bytes()).collect();
    let mut real_bindings = rustc_hash::FxHashMap::default();
    for (obj, renamed) in files.iter().zip(&wrapped) {
        for occurrence in renamed {
            let symbol = &obj.symbols[occurrence.sym as usize];
            if let Some(original) = obj.sym_name(symbol).strip_prefix(b"__real_")
                && originals.contains(original)
            {
                *real_bindings.entry(original.to_vec()).or_insert(false) |= symbol.binding() != STB_WEAK;
            }
        }
    }
    let distinct = sketches.map(NameSketches::estimates);
    if std::env::var_os("XPR").is_some() { eprintln!("XPR phase1 {:.2} ms", xt.elapsed().as_secs_f64() * 1e3); }
    Ok(Phase1 { per_file, wrapped, distinct, real_bindings })
}
/// Prefix sums of per-shard counts: shard `s` owns `offsets[s]..offsets[s + 1]`.
#[inline]
fn shard_offsets(counts: &[u32; NSHARDS]) -> [u32; NSHARDS + 1] {
    let mut offsets = [0u32; NSHARDS + 1];
    for s in 0..NSHARDS {
        offsets[s + 1] = offsets[s] + counts[s];
    }
    offsets
}
/// Record the history a new winner displaces from `g`.
fn record_displaced(history: &mut Vec<UnrebasedPositionalHistory>, g: &Global<'_>, global: ShardGlobalId) {
    match g.rank {
        RANK_UNDEF => {
            if let Some(StrongReference::File(file)) = g.strong_ref() {
                history.push(UnrebasedPositionalHistory::Demand { global, file });
            }
        }
        RANK_WEAK => {
            let Definition::Section(definition) = g.def else { unreachable!("weak winner is a section definition") };
            history.push(UnrebasedPositionalHistory::WeakDefinition { global, file: definition.file });
        }
        RANK_COMMON => history.push(UnrebasedPositionalHistory::CommonDefinition { global }),
        _ => {}
    }
}
/// Resolution state at the phase2/merge boundary. Every OBJECT-file
/// definition is final here — the finish tail only refines undefined
/// names into DSO imports, linker-defined values, or --defsym absolutes,
/// none of which is a section definition — so a gc mark can resolve its
/// section targets from this view while `resolve_finish` runs.
pub struct ResolveMid<'link> {
    pub name_hash_keys: &'link NameHashKeys,
    /// Every global, in its final place; capacity is left for later names.
    pub globals: Vec<Global<'link>>,
    pub shard_out: Vec<ShardOut<'link>>,
    pub file_globals: Vec<&'link mut [GlobalId]>,
    pub errors: Vec<bald_args_diagnostics::ResolveError>,
}
impl ResolveMid<'_> {
    /// The phase-2 definition of `symbols[first_global + local_idx]` of `file`.
    #[inline]
    pub fn peek_def(&self, file: usize, local_idx: usize) -> &Definition {
        &self.globals[self.file_globals[file][local_idx].index()].def
    }
    /// The global `peek_def` reads.
    #[inline]
    pub fn def_slot(&self, file: usize, local_idx: usize) -> usize {
        self.file_globals[file][local_idx].index()
    }

    /// Phase-2 lookup by name. Section definitions are final; anything else
    /// may still be refined by the finish tail.
    pub fn lookup_def(&self, name: &[u8]) -> Option<&Definition> {
        self.lookup_global(name).map(|g| &g.def)
    }

    /// The complete phase-2 global named `name`, before script overrides.
    pub fn lookup_global(&self, name: &[u8]) -> Option<&Global<'_>> {
        let hash = name_hash(name);
        let confirm = name_confirm(self.name_hash_keys, name);
        let shard = &self.shard_out[shard_of_hash(hash)];
        let entry = shard.map.find(confirm, |entry| entry.matches(confirm, name.len()))?;
        Some(&self.globals[entry.global_index() as usize])
    }
}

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

struct Lookahead<'a, 'link> {
    symbols: Cursor<'a, 'link>,
}

impl<'a, 'link> Lookahead<'a, 'link> {
    fn new(files: &'a [FileRef<'link>], per_file: &'a [FileOccurrences<'link>], shard: usize) -> Self {
        let mut ahead = Self { symbols: Cursor::new(files, per_file, shard) };
        for _ in 0..SYMBOL_AHEAD {
            ahead.step();
        }
        ahead
    }

    #[inline(always)]
    fn step(&mut self) {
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

/// A tentative definition's alignment, from its `st_value`. GNU ld rounds
/// one that is not a power of two up to the next (`bfd_log2`); lld rejects it.
fn common_align(value: u64) -> u64 {
    value.max(1).checked_next_power_of_two().unwrap_or(1 << 63)
}

/// Phases 1–2 of resolution: every object-file definition decided, the
/// per-file tables written shard-encoded. `resolve_finish` holds the rest
/// so a gc mark can run concurrently with it.
pub struct ResolvePolicy<'a> {
    pub relocatable: bool,
    pub allow_multiple_def: bool,
    pub duplicate_warnings: Option<&'a bald_args_diagnostics::Diagnostics>,
    pub lld_duplicates: bool,
    pub demangle: bool,
}

pub fn resolve_mid<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    phase1: Phase1<'link>,
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    if !policy.relocatable && files.iter().any(|file| file.section_features.has_excluded(policy.lld_duplicates)) {
        resolve_mid_exclusions::<true>(storage, files, discarded, phase1, policy)
    } else {
        resolve_mid_exclusions::<false>(storage, files, discarded, phase1, policy)
    }
}

fn resolve_mid_exclusions<'link, const EXCLUDE: bool>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    phase1: Phase1<'link>,
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    let xt0 = std::time::Instant::now();
    let ResolvePolicy { relocatable: _, allow_multiple_def, duplicate_warnings, lld_duplicates, demangle } = policy;
    let name_hash_keys = storage.name_hash().keys();
    let Phase1 { per_file, wrapped, distinct, real_bindings } = phase1;

    // Each name belongs to one parallel shard. Walking occurrences in
    // (file, symbol) order preserves serial ELF precedence and duplicate
    // errors. Two passes: the first numbers each shard's names in the order
    // they first occur and writes the shard-local number per (file, symbol);
    // once every shard's count is known, the second applies the resolution
    // rules to `Global`s in their final places and rewrites each number as
    // its final `GlobalId`. Nothing is copied or renumbered afterwards.
    let serial = rayon::current_num_threads() == 1;
    let allocate_globals = |o: &FileRef<'link>| {
        storage.with_arena(|arena| arena.slice_zeroed::<u32>(o.symbols.len().saturating_sub(o.first_global)))
    };
    let mut file_globals: Vec<&'link mut [u32]> = if serial {
        files.iter().map(allocate_globals).collect()
    } else {
        files.par_iter().map(allocate_globals).collect()
    };
    // Each file slice is one retained allocation. Shards share its capability
    // but own disjoint symbol indices selected by the symbol-name hash.
    let fg_out: Vec<(SharedMut<'_, u32>, usize)> = file_globals
        .iter_mut()
        .zip(files)
        .map(|(slots, object)| (SharedMut::new(slots), object.first_global))
        .collect();
    let fg_out = &fg_out;
    // A name's number for each archive-name table key, once met: each key
    // names one string, so one shard alone reads and writes its cell.
    if std::env::var_os("XPR").is_some() { eprintln!("XPR setup-0 {:.2} ms", xt0.elapsed().as_secs_f64() * 1e3); }
    let key_bound = name_table(storage).map_or(0, bald_resolve_lazy_table::LazyTable::name_key_bound);
    let firsts: &[AtomicU32] = if key_bound == 0 {
        &[]
    } else {
        let cells = storage.with_arena(|arena| arena.slice_zeroed::<u32>(key_bound + 1));
        // SAFETY: AtomicU32 has u32's size, alignment and bit validity, and
        // the cells are reached only through this shared atomic view.
        unsafe { &*(std::ptr::from_mut(cells) as *const [AtomicU32]) }
    };
    if std::env::var_os("XPR").is_some() { eprintln!("XPR setup-a {:.2} ms key_bound {} globals {}", xt0.elapsed().as_secs_f64() * 1e3, key_bound, fg_out.len()); }
    // A name's identity without reading its symbol: confirm hash and length.
    let identity_of = |file_idx: usize, occ: &Occ| -> (u64, u32) {
        match occ.name() {
            OccName::Wrapped { index } => {
                let wrapped = &wrapped[file_idx][index];
                (wrapped.confirm, wrapped.name.len() as u32)
            }
            OccName::Original { len, confirm } => (confirm, len as u32),
        }
    };
    let name_of = |file_idx: usize, obj: &FileRef<'link>, occ: &Occ| -> (&'link [u8], u64) {
        // Rebuild the name slice from the strtab (phase 1 stored only its
        // length); --wrap renames live in the side list.
        match occ.name() {
            OccName::Wrapped { index } => {
                let wrapped = &wrapped[file_idx][index];
                debug_assert_eq!(wrapped.sym, occ.sym);
                (wrapped.name, wrapped.confirm)
            }
            OccName::Original { len: 0, confirm } => (b"", confirm),
            OccName::Original { len: name_len, confirm } => {
                let sym = &obj.symbols[occ.sym as usize];
                // SAFETY: a non-zero `occ.len` from `GsymMeta` means
                // `c_str_hash2` bounded the NUL scan inside the immutable
                // `strtab`; the zero case took the branch above.
                let name = unsafe { obj.strtab.get_unchecked(sym.st_name as usize..sym.st_name as usize + name_len) };
                (name, confirm)
            }
        }
    };
    let number_shard = |s: usize| -> Vec<(u64, u32)> {
        // Exact occurrence count for this shard; per-file offsets are u32-bounded,
        // so the sum cannot overflow usize on 64-bit hosts.
        let cap: usize = per_file.iter().map(|(_, off)| (off[s + 1] - off[s]) as usize).sum();
        assert!(cap <= LOCAL_MASK as usize + 1, "too many global symbols in one resolution shard");
        // Size from distinct names or 9/16 occurrences to avoid power-of-two overreservation.
        let reserve = distinct.map_or(cap * 9 / 16, |distinct| distinct[s].min(cap));
        // Names the archive-name table lacks (or every name, without it).
        let mut extra: Shard = Shard::with_capacity_in(if key_bound != 0 { 0 } else { reserve }, ArenaAlloc::new(storage));
        // Each new name's identity (confirm hash, length), in numbering order.
        let mut names: Vec<(u64, u32)> = Vec::with_capacity(reserve);
        for file_idx in 0..files.len() {
            let (occs, offsets) = &per_file[file_idx];
            let occurrences = &occs[offsets[s] as usize..offsets[s + 1] as usize];
            if occurrences.is_empty() {
                continue;
            }
            for (position, occ) in occurrences.iter().enumerate() {
                if let Some(next) = occurrences.get(position + 12)
                    && let Some(cell) = firsts.get(next.key() as usize)
                {
                    prefetch_read(cell);
                }
                let key = occ.key() as usize;
                let local = if key != 0 {
                    match firsts[key].load(Ordering::Relaxed) {
                        0 => {
                            let local = names.len() as u32;
                            names.push(identity_of(file_idx, occ));
                            firsts[key].store(local + 1, Ordering::Relaxed);
                            local
                        }
                        known => known - 1,
                    }
                } else {
                    let (confirm, len) = identity_of(file_idx, occ);
                    extra
                        .entry(confirm, |entry| entry.matches(confirm, len as usize), |entry| entry.table_hash())
                        .or_insert_with(|| {
                            let local = names.len() as u32;
                            names.push((confirm, len));
                            ShardEntry::new(confirm, len, local)
                        })
                        .get()
                        .global_index()
                };
                occ.set_local(local);
            }
        }
        names
    };
    if std::env::var_os("XPR").is_some() { eprintln!("XPR mid setup {:.2} ms", xt0.elapsed().as_secs_f64() * 1e3); }
    let xt = std::time::Instant::now();
    let numbered: Vec<Vec<(u64, u32)>> = if serial {
        (0..NSHARDS).map(number_shard).collect()
    } else {
        (0..NSHARDS).into_par_iter().map(number_shard).collect()
    };
    if std::env::var_os("XPR").is_some() { eprintln!("XPR stage number {:.2} ms", xt.elapsed().as_secs_f64() * 1e3); }
    let mut bases = [0u32; NSHARDS];
    let mut total = 0usize;
    for (shard, names) in numbered.iter().enumerate() {
        bases[shard] = u32::try_from(total).expect("global-symbol count exceeds u32");
        total += names.len();
    }
    u32::try_from(total).expect("global-symbol count exceeds u32");
    // Room for the linker's own names, which resolution appends later.
    let mut globals: Vec<Global<'link>> = Vec::with_capacity(total + total / 64 + 4096);
    let mut regions: Vec<&mut [std::mem::MaybeUninit<Global<'link>>]> = Vec::with_capacity(NSHARDS);
    {
        let mut rest = &mut globals.spare_capacity_mut()[..total];
        for names in &numbered {
            let (region, tail) = std::mem::take(&mut rest).split_at_mut(names.len());
            regions.push(region);
            rest = tail;
        }
    }
    let resolve_shard = |(s, (names, region)): (usize, (Vec<(u64, u32)>, &mut [std::mem::MaybeUninit<Global<'link>>]))| {
        let base = bases[s];
        // The shard's by-name index: every name is distinct here.
        let mut map: Shard = Shard::with_capacity_in(names.len(), ArenaAlloc::new(storage));
        for (index, &(confirm, len)) in names.iter().enumerate() {
            map.insert_unique(confirm, ShardEntry::new(confirm, len, base + index as u32), |entry| entry.table_hash());
        }
        drop(names);
        // The walk meets the shard's names in numbering order: each global
        // is initialized at its first occurrence, below `initialized`.
        let mut initialized = 0usize;
        let region_len = region.len();
        let region_ptr = region.as_mut_ptr().cast::<Global<'link>>();
        let mut errors: Vec<bald_args_diagnostics::ResolveError> = Vec::new();
        let mut unique_sources = None;
        let mut saw_common = false;
        let mut positional_history = Vec::new();
        let mut tls_touched = Vec::new();
        let mut undefined_types = UndefinedTypes::default();
        let mut ahead = prefetch_ahead().then(|| Lookahead::new(files, &per_file, s));

        for (file_idx, obj) in files.iter().enumerate() {
            let (occs, offsets) = &per_file[file_idx];
            let occurrences = &occs[offsets[s] as usize..offsets[s + 1] as usize];
            if occurrences.is_empty() {
                continue;
            }
            let comdat_mask = discarded[file_idx].as_deref();
            let excludes = EXCLUDE && obj.section_features.has_excluded(lld_duplicates);
            let (slots, fg) = fg_out[file_idx];
            for occ in occurrences {
                if let Some(ahead) = &mut ahead {
                    ahead.step();
                }
                let sym_idx = occ.sym as usize;
                let sym = &obj.symbols[sym_idx];
                let idx = sym_idx - fg;
                let local = occ.local();
                // SAFETY: in bounds (parse validated the symbol index) and
                // disjoint: this (file, symbol)'s name belongs to this shard alone.
                unsafe { slots.write(idx, base + local) };
                let gidx = ShardGlobalId::from_u32(local);
                if gidx.index() == initialized {
                    let (name, _) = name_of(file_idx, obj, occ);
                    debug_assert!(initialized < region_len);
                    // SAFETY: `initialized` is below the region's length (the
                    // numbering pass counted this shard's names), and the slot
                    // is still uninitialized.
                    unsafe { region_ptr.add(initialized).write(Global::undefined(name)) };
                    initialized += 1;
                }
                debug_assert!(gidx.index() < initialized);
                // SAFETY: globals below `initialized` are initialized, and
                // this walk alone reaches the region.
                let globals: &mut [Global<'link>] = unsafe { std::slice::from_raw_parts_mut(region_ptr, initialized) };
                let name = globals[gidx.index()].name();
                let g = &mut globals[gidx.index()];
                let excluded = excludes
                    && obj.sym_real_section(sym_idx).is_some_and(|section| {
                        obj.sections[section.index()].sh_flags & bald_elf_types::SHF_EXCLUDE != 0
                    });
                if sym.st_other & 0x80 != 0
                    && matches!(obj.e_machine, bald_elf_types::EM_AARCH64 | bald_elf_types::EM_RISCV)
                {
                    g.variant_cc = true;
                }

                // Visibility is independent of binding strength. Even a
                // weak declaration can constrain a strong definition,
                // regardless of which one appears first.
                let discarded_copy = excluded
                    || comdat_mask.is_some_and(|mask| obj.sym_real_section(sym_idx).is_some_and(|x| mask[x.index()]));
                let visibility = if lld_duplicates && matches!(occ.name(), OccName::Wrapped { .. }) {
                    0
                } else {
                    sym.st_other & 0x3
                };
                // Incoming DEFAULT cannot relax an existing constraint,
                // and is by far the common case. Keep both the Global
                // load and the merge work off that hot path.
                if visibility != 0
                    && !(!lld_duplicates
                        && !discarded_copy
                        && (allow_multiple_def || same_absolute(files, g.def, obj, sym_idx, false))
                        && g.rank == RANK_STRONG
                        && !sym.is_undef()
                        && !sym.is_common()
                        && sym.binding() != STB_WEAK)
                {
                    g.visibility = merge_visibility(g.visibility, visibility);
                }

                if sym.is_undef() {
                    // Visibility and variant conventions were merged above.
                    // Another plain NOTYPE reference cannot refine this state.
                    if sym.sym_type() == STT_NOTYPE && g.strong_ref().is_some() && g.tls & TLS_PLAIN_REFERENCE != 0 {
                        continue;
                    }
                    if sym.sym_type() == STT_TLS {
                        g.tls |= TLS_REFERENCE;
                        tls_touched.push(gidx.get());
                    } else {
                        g.tls |= TLS_PLAIN_REFERENCE;
                    }
                    undefined_types.observe(
                        lld_duplicates,
                        gidx.index(),
                        g,
                        Declaration {
                            file: FileId::from_usize_unchecked(file_idx),
                            symbol_type: sym.sym_type(),
                            weak: sym.binding() == STB_WEAK,
                        },
                    );
                    continue;
                }

                // A definition inside a discarded COMDAT group section does
                // not exist for resolution purposes; the winning group's
                // copy (identical by the ODR) defines the symbol instead.
                if excluded && sym.binding() == STB_WEAK {
                    if lld_duplicates || g.strong_ref().is_none() {
                        g.lost_copy = bald_resolve_types::LostCopy::Weak;
                    }
                    continue;
                }
                if discarded_copy {
                    // If the winning group does not define it too (an ODR
                    // violation), this file's own references are left
                    // pointing at nothing: count the lost definition as a
                    // reference, so an unresolved name is an error rather
                    // than a silent zero, as with ld, lld and mold. A
                    // weak copy is only a weak reference: GNU ld and lld
                    // bind other weak references to zero. Its own file's
                    // references are still refused, as GNU ld refuses
                    // them when the group lost to an LTO object that
                    // internalized the name.
                    if g.lost_copy == bald_resolve_types::LostCopy::None {
                        g.lost_copy = bald_resolve_types::LostCopy::Strong;
                    }
                    if sym.binding() == STB_WEAK {
                        g.lost_copy = bald_resolve_types::LostCopy::Weak;
                    } else if (lld_duplicates || excluded) && g.strong_ref().is_none() {
                        g.set_strong_ref(Some(StrongReference::File(FileId::from_usize_unchecked(file_idx))));
                        g.set_unresolved_type(sym.sym_type());
                    }
                    if lld_duplicates && sym.binding() == bald_elf_types::STB_GNU_UNIQUE {
                        g.lost_copy = bald_resolve_types::LostCopy::Unique;
                    }
                    if g.unresolved_type() == STT_NOTYPE {
                        g.set_unresolved_type(sym.sym_type());
                    }
                    continue;
                }

                // Defined symbols can carry references too: overriding
                // a weak definition must not change its addressing model.
                // Ordinary definitions keep TLS bookkeeping off this path.
                if sym.sym_type() == STT_TLS || g.tls & TLS_REFERENCE != 0 {
                    record_tls_definition(files, file_idx, sym_idx, g, gidx.get(), &mut tls_touched);
                }
                if sym.is_common() {
                    saw_common = true;
                    match g.rank {
                        RANK_STRONG => {} // real definition wins
                        RANK_WEAK if g.unique == UniqueState::SELECTED => {}
                        RANK_COMMON => {
                            // Merge tentative definitions: largest size, strictest alignment.
                            if let Definition::Common { size, align } = &mut g.def {
                                *size = (*size).max(sym.st_size);
                                *align = (*align).max(common_align(sym.st_value));
                            }
                        }
                        _ => {
                            record_displaced(&mut positional_history, g, gidx);
                            g.def = Definition::Common { size: sym.st_size, align: common_align(sym.st_value) };
                            g.set_unresolved_type(sym.sym_type());
                            g.rank = RANK_COMMON;
                        }
                    }
                    continue;
                }

                let weak = sym.binding() == STB_WEAK;
                let unique = lld_duplicates && sym.binding() == bald_elf_types::STB_GNU_UNIQUE;
                if g.rank == RANK_UNDEF {
                    record_displaced(&mut positional_history, g, gidx);
                    g.def = Definition::Section(InputSymbolId::from_usize_unchecked(file_idx, sym_idx));
                    g.unique = if unique { UniqueState::SELECTED } else { UniqueState::NONE };
                    g.rank = if weak || unique { RANK_WEAK } else { RANK_STRONG };
                    continue;
                }
                // An ordinary UNIQUE loses to the selected WEAK in arrival order.
                // Only extracted archive members can reverse that weak ordering.
                if unique
                    && g.rank == RANK_WEAK
                    && g.unique != UniqueState::SELECTED
                    && obj.origin.extraction_order() == 0
                    && !matches!(g.def, Definition::Section(previous) if obj.origin.loaded_before(files[previous.file.index()].origin))
                {
                    if g.unique == UniqueState::NONE {
                        g.unique = UniqueState::lost(file_idx);
                    }
                    continue;
                }
                let rank = if weak || unique { RANK_WEAK } else { RANK_STRONG };
                let previous_unique = (unique || (lld_duplicates && rank == RANK_STRONG))
                    && matches!(g.rank, RANK_WEAK | RANK_COMMON)
                    && (g.unique == UniqueState::SELECTED || (g.unique.is_lost() && !(unique && g.rank == RANK_WEAK)));
                let unique_collision = (unique && g.rank == RANK_STRONG) || previous_unique;
                if (rank == RANK_STRONG && g.rank == RANK_STRONG || unique_collision)
                    && !(allow_multiple_def && unique_collision && (rank > g.rank || (unique && g.rank == RANK_COMMON)))
                {
                    if allow_multiple_def
                        || (lld_duplicates && real_bindings.get(g.name()) == Some(&false))
                        || (!lld_duplicates
                            && (just_section(obj, sym_idx)
                                || matches!(g.def, Definition::Section(previous) if just_section(files[previous.file.index()], previous.sym.index()))))
                        || same_absolute(files, g.def, obj, sym_idx, lld_duplicates)
                        || lld_duplicates && bald_resolve_shard_state::glibc_thunk_duplicate(files, g.def, obj, sym_idx)
                    {
                        continue; // keep the first definition, ignore the rest
                    }
                    let prev = if previous_unique && g.unique.is_lost() {
                        g.unique.lost_file().map_or_else(
                            || {
                                unique_sources.get_or_insert_with(|| {
                                    bald_resolve_shard_state::unique_sources(files, discarded, &per_file, &wrapped, s)
                                })[name]
                            },
                            |file| files[file].name,
                        )
                    } else {
                        g.def.section().map_or("<internal>", |r| files[r.file.index()].name)
                    };
                    let report = format!(
                        "duplicate symbol: {}\n>>> defined in {}\n>>> defined in {}",
                        bald_args_diagnostics::symbol_name(name, demangle, lld_duplicates),
                        prev,
                        obj.name
                    );
                    if let Some(diagnostics) = duplicate_warnings {
                        let _ = bald_elf_error_policy::report(
                            Some(diagnostics),
                            lld_duplicates,
                            anyhow::Error::msg(report),
                        );
                    } else {
                        errors.push(bald_args_diagnostics::ResolveError::new(
                            bald_args_diagnostics::ResolveErrorKind::Duplicate,
                            report,
                        ));
                    }
                    continue;
                }
                let earlier_weak = rank == RANK_WEAK
                    && g.rank == RANK_WEAK
                    && matches!(g.def, Definition::Section(previous) if {
                        let previous = files[previous.file.index()];
                        obj.origin.loaded_before(previous.origin)
                    });
                if unique && g.rank == RANK_WEAK && !earlier_weak && g.unique == UniqueState::NONE {
                    g.unique = UniqueState::lost(file_idx);
                }
                // UNIQUE ties WEAK in arrival order but outranks COMMON.
                // A scalar rank cannot express both relations.
                if rank > g.rank || earlier_weak || (unique && g.rank == RANK_COMMON) {
                    let lost_unique = if g.unique == UniqueState::SELECTED {
                        // Only a section definition is ever selected as unique.
                        UniqueState::lost(g.def.section().unwrap().file.index())
                    } else {
                        g.unique
                    };
                    record_displaced(&mut positional_history, g, gidx);
                    g.def = Definition::Section(InputSymbolId::from_usize_unchecked(file_idx, sym_idx));
                    g.rank = rank;
                    g.unique = if unique {
                        UniqueState::SELECTED
                    } else if rank == RANK_WEAK {
                        lost_unique
                    } else {
                        UniqueState::NONE
                    };
                }
            }
        }
        debug_assert_eq!(initialized, region_len);
        // SAFETY: the walk initialized every global of the region.
        let globals: &mut [Global<'link>] = unsafe { std::slice::from_raw_parts_mut(region_ptr, initialized) };
        let undefined = (globals.iter().enumerate())
            .filter(|(_, global)| global.rank == RANK_UNDEF)
            .map(|(index, _)| GlobalId::from_u32(base + index as u32))
            .collect();
        tls_touched.sort_unstable();
        tls_touched.dedup();
        tls_touched.retain(|&index| globals[index as usize].rank != RANK_UNDEF);
        ShardOut {
            map,
            errors,
            saw_common,
            positional_history: positional_history.into_iter().map(|history: UnrebasedPositionalHistory| history.rebase(base)).collect(),
            undefined,
            tls_candidates: tls_touched.into_iter().map(|index| GlobalId::from_u32(base + index)).collect(),
            marker: std::marker::PhantomData,
        }
    };
    let xt = std::time::Instant::now();
    let work: Vec<_> = numbered.into_iter().zip(regions).enumerate().collect();
    let shard_out: Vec<ShardOut<'link>> = if serial {
        work.into_iter().map(resolve_shard).collect()
    } else {
        work.into_par_iter().map(resolve_shard).collect()
    };
    // SAFETY: the shard regions partition [0, total) and each shard
    // initialized its whole region before its walk.
    unsafe { globals.set_len(total) };
    if std::env::var_os("XPR").is_some() { eprintln!("XPR rules {:.2} ms", xt.elapsed().as_secs_f64() * 1e3); }
    let file_globals = file_globals.into_iter().map(bytemuck::cast_slice_mut).collect();
    ResolveMid { name_hash_keys, globals, shard_out, file_globals, errors: Vec::new() }
}

/// A second definition of an absolute symbol with the same value is not a
/// duplicate: GNU ld ignores it as harmless, and lld does so for a non-zero
/// value (its check reads a zero offset as "no offset"). Both keep the first.
/// Only a strong/strong collision reaches this.
#[cold]
#[inline(never)]
fn same_absolute(files: &[FileRef<'_>], previous: Definition, file: FileRef<'_>, symbol: usize, lld: bool) -> bool {
    let Definition::Section(previous) = previous else {
        return false;
    };
    let previous = &files[previous.file.index()].symbols[previous.sym.index()];
    let symbol = &file.symbols[symbol];
    previous.is_abs() && symbol.is_abs() && previous.st_value == symbol.st_value && !(lld && symbol.st_value == 0)
}

/// Only TLS definitions/references need this check. No extra table walk or
/// type lookup is charged to an ordinary definition's resolution.
#[cold]
#[inline(never)]
fn record_tls_definition(
    files: &[FileRef<'_>],
    file: usize,
    symbol: usize,
    global: &mut Global<'_>,
    index: u32,
    touched: &mut Vec<u32>,
) {
    // An earlier COMMON is TLS only if it was a TLS COMMON.
    let plain_common =
        matches!(global.def, Definition::Common { .. }) && global.tls & bald_resolve_types::TLS_COMMON == 0;
    if files[file].symbols[symbol].is_common() {
        if files[file].symbols[symbol].sym_type() == STT_TLS {
            global.tls |= TLS_REFERENCE | bald_resolve_types::TLS_COMMON;
            if plain_common {
                global.tls |= TLS_PLAIN_REFERENCE;
            }
        } else {
            global.tls |= TLS_PLAIN_REFERENCE;
        }
        touched.push(index);
        return;
    }
    let is_tls = |file: FileRef<'_>, index: usize| {
        let symbol = &file.symbols[index];
        symbol.sym_type() == STT_TLS
            || (symbol.sym_type() == STT_NOTYPE
                && file
                    .sym_real_section(index)
                    .is_some_and(|section| file.sections[section.index()].sh_flags & SHF_TLS != 0))
    };
    if is_tls(files[file], symbol) {
        global.tls |= TLS_REFERENCE;
        touched.push(index);
        let plain = match global.def {
            Definition::Section(previous) => !is_tls(files[previous.file.index()], previous.sym.index()),
            Definition::Common { .. } => plain_common,
            Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => false,
        };
        if plain {
            global.tls |= TLS_PLAIN_REFERENCE;
        }
    } else {
        global.tls |= TLS_PLAIN_REFERENCE;
    }
}

fn just_section(file: FileRef<'_>, symbol: usize) -> bool {
    symbol
        .checked_sub(file.first_global)
        .and_then(|global| file.gsym_meta_all().get(global))
        .is_some_and(|meta| meta.flags & bald_input_types::GsymMeta::JUST_SYMBOLS_SECTION != 0)
}

/// The archive-name table extraction kept for the link, if any.
fn name_table(storage: &LinkStorage) -> Option<&bald_resolve_lazy_table::LazyTable> {
    match storage.name_table() {
        0 => None,
        // SAFETY: extraction retained this table in `storage`, which
        // outlives this borrow, and published its address unchanged.
        address => Some(unsafe { &*(address as *const bald_resolve_lazy_table::LazyTable) }),
    }
}
