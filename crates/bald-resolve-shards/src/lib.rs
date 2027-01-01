//! Parallel final ELF symbol resolution.
use anyhow::{Result, bail};
use bald_cardinality::AtomicSketches;
use bald_elf_types::STB_WEAK;
use bald_error::implementation::integer_context_message as int_context_message;
use bald_input_name::NameHashKeys;
use bald_input_storage::{ArenaAlloc, LinkArena, LinkStorage};
use bald_input_types::{FileRef, GlobalId, GsymMeta};
use bald_par::ParIteratorExt;
use bald_parallel_write::{atomic_u32s, prefetch_ahead};
use bald_resolve_names::number::{Numbers, Symbols, number_names};
use bald_resolve_names::scatter::{Row, Rows, count_shards, scatter};
use bald_resolve_occ::{FileOccurrences, KEYED, Occ, OccName, WrappedOccurrence};
use bald_resolve_shard_state::{ShardOut, UnrebasedPositionalHistory, numbers_fit, undefined_globals};
use bald_resolve_types::{
    Definition, Global, NSHARDS, RANK_UNDEF, Shard, ShardEntry, StrongReference, TLS_PLAIN_REFERENCE, TLS_REFERENCE,
    name_confirm, name_hash, shard_of_hash,
};
use bald_resolve_walk::region::{Clashes, Names, Region};
use bald_resolve_walk::{Inputs, ShardNotes, walk_shard};
use bald_wrap_rename::build_wrap_rename_mode;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU8, AtomicU32, Ordering};
pub struct Phase1<'link> {
    per_file: Vec<FileOccurrences<'link>>,
    /// Each file's global slots: a keyed name's key (`KEYED` set), zero
    /// otherwise; resolution numbers them, then makes them globals.
    slots: Vec<&'link mut [u32]>,
    wrapped: Vec<Vec<WrappedOccurrence<'link>>>,
    distinct: Option<[usize; NSHARDS]>,
    real_bindings: rustc_hash::FxHashMap<Vec<u8>, bool>,
    /// Per file, the shards holding an occurrence without a key.
    unkeyed: Vec<u16>,
    /// The archive-name table's partition (`LazyTable::key_ranges`) and,
    /// per name index below its end, whether an occurrence holds the name.
    keyed: Option<KeyedNames<'link>>,
}
/// A shard's key words: (first word, each word's base, each word's bits).
type KeyWords<'a> = Vec<(usize, &'a mut [u32], &'a mut [u64])>;
struct KeyedNames<'link> {
    ranges: &'link [usize],
    seen: Vec<u8>,
}
/// Each file's occurrences are stably counting-sorted into shard buckets.
/// Visiting files in command-line order thus
/// preserves single-list resolution order.
pub fn resolve_phase1<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    wrap: &[String],
    lld: bool,
    keyed_numbering: bool,
) -> Result<Phase1<'link>> {
    let name_hash_keys = storage.name_hash().keys();
    // --wrap redirects undefined references only. LinkStorage retains the derived names.
    let wrap_rename = build_wrap_rename_mode(storage, wrap, lld);
    // Sampled candidates only: the exact lookup below confirms the name.
    let renamed = bald_name_routes::Routes::new(wrap_rename.iter().map(|(name, _)| (*name, 0)));
    // Establish representation bounds before the parallel counting/scatter.
    if files.len() > StrongReference::MAX_FILES {
        bail!("regular input-file count exceeds the packed strong-reference limit");
    }
    let mut occurrences = 0usize;
    for obj in files {
        u32::try_from(obj.symbols.len()).map_err(|conversion_error| {
            int_context_message(conversion_error, format!("{}: symbol count exceeds u32", obj.name))
        })?;
        let global_count = obj.symbols.len() - obj.first_global.min(obj.symbols.len());
        if obj.gsym_meta_all().len() != global_count {
            bail!("{}: global-symbol metadata count is inconsistent", obj.name);
        }
        if !bald_resolve_occ::original_lengths_fit(obj.strtab.len(), obj.gsym_meta_all()) {
            bail!("{}: global symbol name exceeds the packed occurrence limit", obj.name);
        }
        occurrences += global_count;
    }
    // Reuse archive keys. Rows without keys probe the same table in parallel.
    let table = bald_resolve_name_keys::table(storage);
    let key_bound = table.map_or(0, bald_resolve_lazy_table::LazyTable::name_key_bound);
    let file_keys = bald_resolve_name_keys::rows(
        storage,
        files.iter().map(|obj| (obj.gsym_meta.as_ptr() as usize, obj.gsym_meta.len())),
    )
    .filter(|&(bound, _)| bound == key_bound)
    .map_or_else(Vec::new, |(_, keys)| keys);
    let file_keys = &file_keys;
    // Shards own whole key ranges. Small links and version aliases beyond
    // the partition go unkeyed. The following cases also use first
    // occurrence order, which measured as fast as numbering by key.
    // - the caller asks (`keyed_numbering`: shared outputs look up their
    //   exports by name, slower through the larger table);
    // - the table filters definitions: it holds an unqueried one when the
    //   filter's per-link random hash lets it through, so its names, and
    //   so their numbering, would differ from run to run;
    // - more than an eighth of the occurrences (objects' globals) have no
    //   member row, and each would probe the table for its key.
    let rowed: usize = file_keys.iter().flatten().map(|rows| rows.len()).sum();
    let ranges = table
        .filter(|table| !table.filters_definitions())
        .filter(|_| bald_resolve_name_keys::use_partition(keyed_numbering, occurrences, rowed))
        .and_then(bald_resolve_lazy_table::LazyTable::key_ranges)
        .filter(|ranges| bald_resolve_name_keys::valid_partition(ranges, NSHARDS));
    let partition_end = ranges.map_or(0, |ranges| ranges[ranges.len() - 1]);
    let marks: Vec<_> = if partition_end == 0 {
        Vec::new()
    } else {
        par.into_iter(0..partition_end).map(|_| AtomicU8::new(0)).collect()
    };
    let seen: &[AtomicU8] = &marks;
    // Without keys, every name goes in a shard map: size each from a
    // sketch of its distinct names.
    let sketches = (partition_end == 0 && bald_performance_policy::symbols::PRODUCTION.sketch_shard_names(occurrences))
        .then(|| AtomicSketches::new(NSHARDS));
    let sketches = sketches.as_ref();
    let key_of = |keys: Option<&[usize]>, row: usize, (hash, confirm, len): (u64, u64, usize)| -> u32 {
        let probe = || table.and_then(|table| table.entry(hash, confirm, len)).map_or(0, |entry| entry.key());
        mark_key(keys, row, len, seen, probe)
    };
    let serial = rayon::current_num_threads() == 1;
    let file_rows = |file: usize| {
        let obj = files[file];
        let keys = file_keys.get(file).copied().flatten();
        let key_of = move |row: Option<usize>, name: (u64, u64, usize)| key_of(row.and(keys), row.unwrap_or(0), name);
        FileRows { metas: obj.gsym_meta_all(), sketches, first: obj.first_global.min(obj.symbols.len()), key_of }
    };
    let collect_occurrences = |par: &bald_par::Par, (file_idx, obj): (usize, &FileRef<'link>)| {
        storage.with_arena(|arena| {
            let mut rows = file_rows(file_idx);
            let fg = rows.first;
            let n = rows.metas.len();
            let slots = arena.slice_zeroed::<u32>(n);
            // The arena supplies zeroed storage. An unwritten slot would
            // look like a record for symbol zero, so every cursor still
            // needs to reach the next shard's offset.
            if wrap_rename.is_empty() {
                let (sorted, offsets, unkeyed) = if !serial && n >= 4 * SYMBOL_RUN {
                    let sorted = arena.slice_zeroed(n);
                    let (offsets, unkeyed) = scatter_large(par, &rows, sorted, slots);
                    (sorted, offsets, unkeyed)
                } else {
                    let offsets = shard_offsets(&count_shards(&mut rows, n));
                    let sorted = arena.slice_sparse_prefault(n);
                    let unkeyed = scatter(&mut rows, n, &offsets, sorted, slots);
                    (sorted, offsets, unkeyed)
                };
                return (one_file(arena, sorted, offsets), (Vec::new(), unkeyed, slots));
            }
            // --wrap is the only case whose final route differs from the
            // parse-time metadata. Record just those exceptional rows while
            // counting; the ordinary rows still scatter directly from
            // `metas`, so this path also needs no all-symbol scratch table.
            let rename = |row: usize, m: &GsymMeta| {
                // The parse-time length and route sample reject nearly every
                // name before its symbol or strtab line is read.
                let sym = &obj.symbols[fg + row];
                if m.len == 0 || !renamed.sampled(m.len, m.h) || !sym.is_undef() {
                    return None;
                }
                let start = sym.st_name as usize;
                wrap_rename.get(&obj.strtab[start..start + m.len as usize]).copied()
            };
            let mut rows = WrappedRows { file: rows, rename, keys: name_hash_keys, wrapped: Vec::new(), next: 0 };
            let offsets = shard_offsets(&count_shards(&mut rows, n));
            let sorted = arena.slice_sparse_prefault(n);
            let unkeyed = scatter(&mut rows, n, &offsets, sorted, slots);
            (one_file(arena, sorted, offsets), (rows.wrapped, unkeyed, slots))
        })
    };
    // Keep at least four batches per worker, and split expensive batches back into independent work.
    // Wrapped symbols can move between shards and need a per-file list of renames.
    let batch = (files.len() / rayon::current_num_threads() / 4).min(128);
    let per_file: Vec<_> = if serial {
        files.iter().enumerate().map(|file| collect_occurrences(par, file)).collect()
    } else if wrap_rename.is_empty() && batch >= 16 && files.len() >= 4096 {
        par.chunks(files, batch)
            .enumerate()
            .map_par(|par, (index, group)| {
                let start = index * batch;
                if group.iter().map(|obj| obj.gsym_meta_all().len()).sum::<usize>() >= 4 * SYMBOL_RUN {
                    return par
                        .iter(group)
                        .enumerate()
                        .map_par(|par, (i, obj)| collect_occurrences(par, (start + i, obj)))
                        .collect();
                }
                storage.with_arena(|arena| scatter_batch(arena, group.len(), |i| file_rows(start + i)))
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flatten()
            .collect()
    } else {
        par.iter(files).enumerate().map_par(collect_occurrences).collect()
    };
    let (per_file, rest): (Vec<_>, Vec<FileRest<'_, 'link>>) = per_file.into_iter().unzip();
    let (mut wrapped, mut unkeyed, mut slots) =
        (Vec::with_capacity(files.len()), Vec::with_capacity(files.len()), Vec::with_capacity(files.len()));
    for (file_wrapped, file_unkeyed, file_slots) in rest {
        wrapped.push(file_wrapped);
        unkeyed.push(file_unkeyed);
        slots.push(file_slots);
    }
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
    // Without a sketch, size each shard's map for half its occurrences: every
    // name occurs at least once, most more, and growing the map costs more.
    let distinct = Some(sketches.map_or_else(
        || {
            let totals = par
                .iter(&per_file)
                .map(|(_, starts, ends): &FileOccurrences<'_>| std::array::from_fn(|s| ends[s] - starts[s]))
                .reduce(|| [0u32; NSHARDS], |a, b| std::array::from_fn(|s| a[s] + b[s]));
            std::array::from_fn(|s| totals[s] as usize / 2)
        },
        |sketches| std::array::from_fn(|shard| sketches.snapshot(shard).capacity()),
    ));
    // All marking tasks have joined. Consume the atomic flags before numbering names.
    let keyed = ranges.map(|ranges| KeyedNames { ranges, seen: marks.into_iter().map(AtomicU8::into_inner).collect() });
    Ok(Phase1 { per_file, slots, wrapped, distinct, real_bindings, unkeyed, keyed })
}
/// A file's phase-1 products beside its occurrences: wrapped names, the
/// shards holding unkeyed names, and its global slots.
type FileRest<'w, 'link> = (Vec<WrappedOccurrence<'w>>, u16, &'link mut [u32]);

/// A single file needs only one boundary row. Its ends are its starts shifted by one.
fn one_file<'link>(
    arena: &mut LinkArena<'_, 'link>,
    sorted: &'link [Occ],
    starts: [u32; NSHARDS + 1],
) -> FileOccurrences<'link> {
    let boundaries = arena.boxed([starts[NSHARDS]; NSHARDS + 2]);
    boundaries[..=NSHARDS].copy_from_slice(&starts);
    (sorted, boundaries.first_chunk().unwrap(), boundaries.last_chunk().unwrap())
}

/// Put consecutive files' entries for a shard together so numbering and resolution
/// can stream through them. Each file still has its own symbol numbers and key slots.
/// The caller bounds the entire batch by four symbol runs, well below u32::MAX.
fn scatter_batch<'a, 'link, K: Fn(Option<usize>, (u64, u64, usize)) -> u32>(
    arena: &mut LinkArena<'_, 'link>,
    files: usize,
    file: impl Fn(usize) -> FileRows<'a, 'link, K>,
) -> Vec<(FileOccurrences<'link>, FileRest<'link, 'link>)> {
    // At first these are counts of all earlier files' entries for each shard.
    let bounds = arena.slice(files + 1, [0u32; NSHARDS + 1]);
    let mut total = [0u32; NSHARDS];
    for (i, row) in bounds[..files].iter_mut().enumerate() {
        let mut rows = file(i);
        let n = rows.metas.len();
        let counts = count_shards(&mut rows, n);
        row[..NSHARDS].copy_from_slice(&total);
        for (sum, count) in total.iter_mut().zip(counts) {
            *sum += count;
        }
    }
    bounds[files][..NSHARDS].copy_from_slice(&total);
    // Shift each column into the shard's part of the shared array. Successive
    // rows now bound a file's disjoint intervals, including empty ones.
    let offsets = shard_offsets(&total);
    for row in bounds.iter_mut() {
        for (n, x) in row.iter_mut().zip(offsets) {
            *n += x;
        }
    }
    let sorted = arena.slice_sparse_prefault::<Occ>(offsets[NSHARDS] as usize);
    let mut per_file = Vec::with_capacity(files);
    for (i, starts) in bounds[..files].iter().enumerate() {
        let mut rows = file(i);
        let n = rows.metas.len();
        let slots = arena.slice_zeroed::<u32>(n);
        let mask = scatter(&mut rows, n, starts, sorted, slots);
        per_file.push((mask, slots));
    }
    let sorted: &'link [Occ] = sorted;
    bounds
        .array_windows::<2>()
        .zip(per_file)
        .map(|([lo, hi], (mask, slots))| ((sorted, lo, hi), (Vec::new(), mask, slots)))
        .collect()
}

/// Prefix sums of per-shard counts: shard `s` owns `offsets[s]..offsets[s + 1]`.
#[inline]
fn shard_offsets(counts: &[u32; NSHARDS]) -> [u32; NSHARDS + 1] {
    let mut offsets = [0u32; NSHARDS + 1];
    let (counts, out) = (counts.as_slice(), offsets.as_mut_slice());
    for s in 0..NSHARDS {
        out[s + 1] = out[s] + counts[s];
    }
    offsets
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
    /// The globals of names the archive-name table holds; the shard maps
    /// hold the other names.
    pub keyed: Option<bald_resolve_names::KeyedNames<'link>>,
    /// With `ResolvePolicy::def_sections`, per global: its section
    /// definition's section index + 1, as the walk selected it with the
    /// symbol at hand (GC's targets skip reading it again); 0 otherwise.
    /// Empty when not recorded.
    pub def_sections: Vec<u32>,
}
impl ResolveMid<'_> {
    /// Phase-2 lookup by name. Section definitions are final; anything else
    /// may still be refined by the finish tail.
    pub fn lookup_def(&self, name: &[u8]) -> Option<&Definition> {
        self.lookup_global(name).map(|g| &g.def)
    }

    /// The complete phase-2 global named `name`, before script overrides.
    pub fn lookup_global(&self, name: &[u8]) -> Option<&Global<'_>> {
        let hash = name_hash(name);
        let confirm = name_confirm(self.name_hash_keys, name);
        if let Some(keyed) = &self.keyed
            && let Some(global) = keyed.find(hash, confirm, name.len())
        {
            return Some(&self.globals[global as usize]);
        }
        let shard = &self.shard_out[shard_of_hash(hash)];
        let entry = shard.map.find(confirm, |entry| entry.matches(confirm, name.len()))?;
        Some(&self.globals[entry.global_index() as usize])
    }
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
    /// How many errors the link prints (0 for all): duplicates past it have
    /// only their first line.
    pub error_limit: usize,
    /// Record each global's defining section (`ResolveMid::def_sections`).
    pub def_sections: bool,
}

pub fn resolve_mid<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    phase1: Phase1<'link>,
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    let exclude =
        !policy.relocatable && files.iter().any(|file| file.section_features.has_excluded(policy.lld_duplicates));
    if exclude {
        resolve_mid_exclusions::<true>(par, storage, files, discarded, phase1, policy)
    } else {
        resolve_mid_exclusions::<false>(par, storage, files, discarded, phase1, policy)
    }
}

fn resolve_mid_exclusions<'link, const EXCLUDE: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    phase1: Phase1<'link>,
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    let ResolvePolicy {
        relocatable: _,
        allow_multiple_def,
        duplicate_warnings,
        lld_duplicates,
        demangle,
        error_limit,
        def_sections,
    } = policy;
    let definitions = bald_resolve_binding::DefinitionPolicy { lld_duplicates, allow_multiple_def };
    let name_hash_keys = storage.name_hash().keys();
    let Phase1 { per_file, slots: file_globals, wrapped, distinct, real_bindings, unkeyed, keyed } = phase1;

    // Each name belongs to one shard. After numbering names locally, visit
    // occurrences in (file, symbol) order for ELF precedence. Assign final
    // IDs and resolve globals in place once all shard sizes are known.
    let serial = rayon::current_num_threads() == 1;
    let mut file_globals = file_globals;
    // Each file slice is one retained allocation. Shards share its capability
    // but own disjoint symbol indices selected by the symbol-name hash.
    let fg_out: Vec<(&[AtomicU32], usize)> =
        file_globals.iter_mut().zip(files).map(|(slots, object)| (atomic_u32s(slots), object.first_global)).collect();
    let fg_out = &fg_out;
    // Keyed names come first in their shard, numbered by key order.
    // Per 64-key word, `word_bits` marks the keys that occur and
    // `word_bases` counts those in preceding words.
    let words = keyed.as_ref().map_or(0, |keyed| keyed.seen.len() / bald_resolve_lazy_table::KEY_WORD);
    let mut word_bases: Vec<u32> = vec![0; words];
    let mut word_bits: Vec<u64> = vec![0; words];
    let mut owned: Vec<KeyWords<'_>> = (0..NSHARDS).map(|_| Vec::new()).collect();
    if let Some(keyed) = &keyed {
        let (mut bases_rest, mut bits_rest) = (word_bases.as_mut_slice(), word_bits.as_mut_slice());
        for (table_shard, range) in keyed.ranges.windows(2).enumerate() {
            let count = (range[1] - range[0]) / bald_resolve_lazy_table::KEY_WORD;
            let (bases, tail) = std::mem::take(&mut bases_rest).split_at_mut(count);
            bases_rest = tail;
            let (bits, tail) = std::mem::take(&mut bits_rest).split_at_mut(count);
            bits_rest = tail;
            owned[table_shard % NSHARDS].push((range[0] / bald_resolve_lazy_table::KEY_WORD, bases, bits));
        }
    }
    let seen: &[u8] = keyed.as_ref().map_or(&[], |keyed| &keyed.seen);
    let seen = bald_resolve_names::key_words(seen);
    // Number the shard's keyed names, then its unkeyed ones in the order
    // they first occur (file, symbol), after them.
    let number_shard = |(s, owned): (usize, KeyWords<'_>)| -> (u32, u32, Shard) {
        let mut keyed_count = 0u32;
        for (first_word, bases, bits) in owned {
            keyed_count = bald_resolve_names::number_range(seen, first_word, bases, bits, keyed_count);
        }
        let reserve = distinct.map_or(0, |distinct| distinct[s]);
        let mut extra: Shard = Shard::with_capacity_in(reserve, ArenaAlloc::new(storage));
        let mut symbols = ShardSymbols {
            shard: s,
            per_file: &per_file,
            wrapped: &wrapped,
            unkeyed: &unkeyed,
            file: 0,
            occurrences: &[],
            ahead: prefetch_ahead(),
        };
        let unkeyed_count = number_names(&mut symbols, &mut ShardNames(&mut extra), files.len(), keyed_count);
        assert!(numbers_fit(keyed_count, unkeyed_count), "too many global symbols in one resolution shard");
        (keyed_count, unkeyed_count, extra)
    };
    let numbered: Vec<(u32, u32, Shard)> = if serial {
        owned.into_iter().enumerate().map(number_shard).collect()
    } else {
        par.into_iter(owned).enumerate().map(number_shard).collect()
    };
    // Both the name index and file slots use these shard bases.
    let mut bases = [0u32; NSHARDS];
    let total = global_bases(&numbered, &mut bases).expect("global-symbol count exceeds u32") as usize;
    if let Some(keyed) = &keyed {
        for (table_shard, range) in keyed.ranges.windows(2).enumerate() {
            let words = range[0] / bald_resolve_lazy_table::KEY_WORD..range[1] / bald_resolve_lazy_table::KEY_WORD;
            bald_resolve_names::rebase_keys(&mut word_bases[words], bases[table_shard % NSHARDS]);
        }
    }
    let (word_bases, word_bits) = (&word_bases, &word_bits);
    // Room for the linker's own names, which resolution appends later.
    let mut globals: Vec<Global<'link>> = Vec::with_capacity(total + total / 64 + 4096);
    let mut regions: Vec<&mut [std::mem::MaybeUninit<Global<'link>>]> = Vec::with_capacity(NSHARDS);
    {
        let mut rest = &mut globals.spare_capacity_mut()[..total];
        for (keyed_count, unkeyed_count, _) in &numbered {
            let (region, tail) = std::mem::take(&mut rest).split_at_mut((keyed_count + unkeyed_count) as usize);
            regions.push(region);
            rest = tail;
        }
    };
    let mut def_sections = vec![0u32; if def_sections { total } else { 0 }];
    let mut section_regions: Vec<&mut [u32]> = Vec::with_capacity(NSHARDS);
    {
        let mut rest = def_sections.as_mut_slice();
        for (keyed_count, unkeyed_count, _) in &numbered {
            let len = if rest.is_empty() { 0 } else { (keyed_count + unkeyed_count) as usize };
            let (region, tail) = std::mem::take(&mut rest).split_at_mut(len);
            section_regions.push(region);
            rest = tail;
        }
    }
    type Slots<'r, 'link> = &'r mut [std::mem::MaybeUninit<Global<'link>>];
    // A shard's names, its region of the table and of `def_sections`.
    type Work<'r, 'link> = (((u32, u32, Shard), Slots<'r, 'link>), &'r mut [u32]);
    let inputs = Inputs { files, discarded, policy: definitions };
    let names = Names { files, per_file: &per_file, wrapped: &wrapped, word_bases, word_bits, slots: fg_out };
    // The shards with a name defined twice, and where.
    let clashed = bald_par::Mutex::new(Vec::new());
    let resolve_shard = |(s, (((_, _, mut map), region), sections)): (usize, Work<'_, 'link>)| {
        let base = bases[s];
        // The shard's map of unkeyed names, now by global.
        for entry in map.iter_mut() {
            entry.rebase(base);
        }
        let mut region = Region::<EXCLUDE>::new(names, s, base, lld_duplicates, region, prefetch_ahead());
        let mut notes = ShardNotes::default();
        let mut clashes = Clashes {
            inputs: &inputs,
            names,
            shard: s,
            real_bindings: &real_bindings,
            demangle,
            unique_sources: None,
            errors: Vec::new(),
            places: Vec::new(),
        };
        walk_shard(&inputs, &mut region, sections, &mut notes, &mut clashes);
        if !clashes.places.is_empty() {
            let places = std::mem::take(&mut clashes.places);
            clashed.with(|all| all.push((s, places)));
        }
        let ShardNotes { undefined_types: _, mut tls_touched, positional_history, saw_common } = notes;
        let globals = region.finish();
        let undefined = undefined_globals(globals, base);
        tls_touched.sort_unstable();
        tls_touched.dedup();
        // An undefined name stays a candidate only when a TLS and a non-TLS
        // reference disagree (Mold #1788); one a definition never binds
        // has nothing else to mismatch.
        tls_touched.retain(|&index| {
            let global = &globals[index as usize];
            global.rank != RANK_UNDEF
                || global.tls & (TLS_REFERENCE | TLS_PLAIN_REFERENCE) == TLS_REFERENCE | TLS_PLAIN_REFERENCE
        });
        ShardOut {
            map,
            errors: clashes.errors,
            saw_common,
            positional_history: positional_history
                .into_iter()
                .map(|history: UnrebasedPositionalHistory| history.rebase(base))
                .collect(),
            undefined,
            tls_candidates: tls_touched.into_iter().map(|index| GlobalId::from_u32(base + index)).collect(),
            marker: std::marker::PhantomData,
        }
    };
    let work: Vec<_> = numbered.into_iter().zip(regions).zip(section_regions).enumerate().collect();
    let mut shard_out: Vec<ShardOut<'link>> = if serial {
        work.into_iter().map(resolve_shard).collect()
    } else {
        par.into_iter(work).map(resolve_shard).collect()
    };
    let mut clashed = clashed.into_inner();
    if !clashed.is_empty() {
        clashed.sort_unstable_by_key(|&(shard, _)| shard);
        let mut places = clashed.into_iter().flat_map(|(_, places)| places);
        let errors = shard_out.iter_mut().flat_map(|out| &mut out.errors).zip(&mut places);
        // `--noinhibit-exec` prints them all, as warnings.
        let limit = if duplicate_warnings.is_some() { 0 } else { error_limit };
        bald_resolve_walk::region::add_places(files, errors, limit, (demangle, lld_duplicates));
    }
    // Reported here, sorted like errors, since shards finish in any order.
    if let Some(diagnostics) = duplicate_warnings {
        let mut duplicates: Vec<_> = shard_out.iter_mut().flat_map(|out| std::mem::take(&mut out.errors)).collect();
        duplicates.sort_unstable();
        for error in duplicates {
            let _ = bald_elf_error_policy::report(Some(diagnostics), lld_duplicates, anyhow::Error::msg(error.message));
        }
    }
    // SAFETY: the shard regions partition [0, total) and each shard
    // initialized its whole region before its walk.
    unsafe { globals.set_len(total) };
    let file_globals = file_globals.into_iter().map(bytemuck::cast_slice_mut).collect();
    let keyed = keyed
        .zip(bald_resolve_name_keys::table(storage))
        .map(|(_, table)| bald_resolve_names::KeyedNames::new(table, word_bases.clone(), word_bits.clone()));
    ResolveMid { name_hash_keys, globals, shard_out, file_globals, errors: Vec::new(), keyed, def_sections }
}

/// Reuse an extraction row when present. Only a key inside the
/// partition can supply a slot and a corresponding occurrence byte.
#[inline(always)]
fn occurrence_key<'a, T>(
    keys: Option<&[usize]>,
    row: usize,
    len: usize,
    seen: &'a [T],
    probe: impl FnOnce() -> usize,
) -> Option<(&'a T, u32)> {
    // An empty name is never keyed, so its occurrences agree.
    if len == 0 || seen.is_empty() {
        return None;
    }
    let saved = match keys {
        Some(rows) => rows[row] >> 2,
        None => 0,
    };
    let key = if saved == 0 { probe() } else { saved };
    assert!(key < KEYED as usize, "archive-name table key exceeds the slot encoding");
    let cell = seen.get(key.wrapping_sub(1))?;
    Some((cell, key as u32))
}

/// The key of a name, or 0 without one. Its byte in `seen` says that the name occurs.
#[inline(always)]
fn mark_key(keys: Option<&[usize]>, row: usize, len: usize, seen: &[AtomicU8], probe: impl FnOnce() -> usize) -> u32 {
    let Some((cell, key)) = occurrence_key(keys, row, len, seen, probe) else {
        return 0;
    };
    // Test first: most names occur more than once, and a line only read
    // stays shared between cores.
    if cell.load(Ordering::Relaxed) == 0 {
        cell.store(1, Ordering::Relaxed);
    }
    key
}

#[inline(always)]
fn encode_key(key: u32) -> u32 {
    key | KEYED
}

/// The global names of one file, while they go to their shards.
#[derive(Clone, Copy)]
struct FileRows<'a, 'link, K> {
    metas: &'link [GsymMeta],
    sketches: Option<&'a AtomicSketches>,
    /// The index of the first global symbol.
    first: usize,
    /// The key of a name, in the row of a symbol or in none.
    key_of: K,
}

impl<K: Fn(Option<usize>, (u64, u64, usize)) -> u32> FileRows<'_, '_, K> {
    #[inline(always)]
    fn count(&self, (hash, confirm): (u64, u64)) -> usize {
        let shard = shard_of_hash(hash);
        if let Some(sketches) = self.sketches {
            sketches.insert(shard, confirm);
        }
        shard
    }
}

/// A name with this hash. It has a key unless `key` is zero.
#[inline(always)]
fn keyed_row(hash: u64, key: u32, entry: impl Fn(bool) -> Occ) -> Row<Occ> {
    let shard = shard_of_hash(hash);
    // Each branch makes its own entry, which saves a conditional move.
    if key == 0 {
        Row { shard, slot: 0, entry: entry(false) }
    } else {
        Row { shard, slot: encode_key(key), entry: entry(true) }
    }
}

impl<K: Fn(Option<usize>, (u64, u64, usize)) -> u32> Rows<Occ> for FileRows<'_, '_, K> {
    #[inline(always)]
    fn counted(&mut self, row: usize) -> usize {
        let m = &self.metas[row];
        self.count((m.h, m.c))
    }

    #[inline(always)]
    fn next(&mut self, row: usize) -> Row<Occ> {
        let m = &self.metas[row];
        let key = (self.key_of)(Some(row), (m.h, m.c, m.len as usize));
        keyed_row(m.h, key, |keyed| Occ::original((self.first + row) as u32, m.len, m.c, keyed))
    }
}

const SYMBOL_RUN: usize = 1 << 14;

/// Give each consecutive run of a large object its own part of each shard.
/// Run order within a shard preserves symbol order even for repeated names.
fn scatter_large<K>(
    par: &bald_par::Par,
    rows: &FileRows<'_, '_, K>,
    sorted: &mut [Occ],
    slots: &mut [u32],
) -> ([u32; NSHARDS + 1], u16)
where
    K: Fn(Option<usize>, (u64, u64, usize)) -> u32 + Copy + Sync,
{
    let counts: Vec<_> = par
        .chunks(rows.metas, SYMBOL_RUN)
        .map(|metas| count_shards(&mut FileRows { metas, ..*rows }, metas.len()))
        .collect();
    let mut totals = [0; NSHARDS];
    for run in &counts {
        for (total, count) in totals.iter_mut().zip(run) {
            *total += count;
        }
    }
    let offsets = shard_offsets(&totals);
    // Cut by shard first, then in input order within every shard.
    let mut rest = sorted;
    let mut shards = totals.map(|size| rest.split_off_mut(..size as usize).unwrap());
    let targets: Vec<[_; NSHARDS]> = counts
        .iter()
        .map(|count| std::array::from_fn(|s| shards[s].split_off_mut(..count[s] as usize).unwrap()))
        .collect();
    let unkeyed = par
        .into_iter(targets)
        .zip_eq(par.chunks_mut(slots, SYMBOL_RUN))
        .enumerate()
        .map(|(index, (targets, slots))| {
            let mut out = targets.map(|entries| entries.iter_mut());
            // Use whole-file row numbers for both the symbol table and archive keys.
            let mut file = *rows;
            let mut empty = 0;
            for (row, slot) in (index * SYMBOL_RUN..).zip(slots) {
                let item = file.next(row);
                *slot = item.slot;
                if item.slot == 0 {
                    empty |= 1 << item.shard;
                }
                *out[item.shard].next().unwrap() = item.entry;
            }
            debug_assert!(out.iter().all(|rest| rest.len() == 0));
            empty
        })
        .reduce(|| 0, |a, b| a | b);
    (offsets, unkeyed)
}

/// The same if --wrap renames some of them.
struct WrappedRows<'a, 'link, K, F> {
    file: FileRows<'a, 'link, K>,
    /// The new name of a symbol, if it has one.
    rename: F,
    keys: &'link NameHashKeys,
    /// The renamed symbols in their order, and which of them comes next.
    wrapped: Vec<WrappedOccurrence<'link>>,
    next: usize,
}

impl<'link, K, F> Rows<Occ> for WrappedRows<'_, 'link, K, F>
where
    K: Fn(Option<usize>, (u64, u64, usize)) -> u32,
    F: Fn(usize, &GsymMeta) -> Option<&'link [u8]>,
{
    #[inline(always)]
    fn counted(&mut self, row: usize) -> usize {
        let m = &self.file.metas[row];
        let mut name = (m.h, m.c);
        if let Some(renamed) = (self.rename)(row, m) {
            let (hash, confirm) = (name_hash(renamed), name_confirm(self.keys, renamed));
            let sym = (self.file.first + row) as u32;
            self.wrapped.push(WrappedOccurrence { sym, name: renamed, hash, confirm });
            name = (hash, confirm);
        }
        self.file.count(name)
    }

    #[inline(always)]
    fn next(&mut self, row: usize) -> Row<Occ> {
        let renamed = self.wrapped.get(self.next).filter(|wrapped| wrapped.sym as usize == self.file.first + row);
        let Some(&WrappedOccurrence { sym, name, hash, confirm }) = renamed else {
            return self.file.next(row);
        };
        let key = (self.file.key_of)(None, (hash, confirm, name.len()));
        let index = self.next as u32;
        self.next += 1;
        keyed_row(hash, key, |keyed| Occ::wrapped(sym, index, keyed))
    }
}

/// The symbols of one shard, while its names get their numbers.
struct ShardSymbols<'a, 'link> {
    shard: usize,
    per_file: &'a [FileOccurrences<'link>],
    wrapped: &'a [Vec<WrappedOccurrence<'link>>],
    /// For each file, the shards with a name that has no key.
    unkeyed: &'a [u16],
    file: usize,
    occurrences: &'link [Occ],
    ahead: bool,
}

impl ShardSymbols<'_, '_> {
    /// Each file's offsets row and first occurrence are scattered.
    #[inline(always)]
    fn prefetch(&self, file: usize) {
        if let Some((_, far, _)) = self.per_file.get(file + 16) {
            bald_parallel_write::prefetch_read(&far[self.shard]);
        }
        if let Some((occs, near, _)) = self.per_file.get(file + 8)
            && let Some(first) = occs.get(near[self.shard] as usize)
        {
            bald_parallel_write::prefetch_read(first);
        }
    }
}

impl Symbols for ShardSymbols<'_, '_> {
    #[inline(always)]
    fn enter(&mut self, file: usize) -> (usize, usize) {
        let shard = self.shard;
        if self.ahead {
            self.prefetch(file);
        }
        if self.unkeyed[file] & (1 << shard) == 0 {
            return (0, 0);
        }
        let (occurrences, starts, ends) = self.per_file[file];
        // A slice of its own, so that no access needs a bounds check.
        (self.file, self.occurrences) = (file, &occurrences[starts[shard] as usize..ends[shard] as usize]);
        (0, self.occurrences.len())
    }

    /// A name's identity without reading its symbol.
    #[inline(always)]
    fn identity(&self, at: usize) -> Option<(u64, u32)> {
        let occ = &self.occurrences[at];
        if occ.keyed() {
            return None;
        }
        Some(match occ.name() {
            OccName::Wrapped { index } => {
                let wrapped = &self.wrapped[self.file][index];
                (wrapped.confirm, wrapped.name.len() as u32)
            }
            OccName::Original { len, confirm } => (confirm, len as u32),
        })
    }

    #[inline(always)]
    fn number(&mut self, at: usize, local: u32) {
        self.occurrences[at].set_local(local);
    }
}

struct ShardNames<'a>(&'a mut Shard);

impl Numbers for ShardNames<'_> {
    #[inline(always)]
    fn find_or_add(&mut self, confirm: u64, len: u32, keyed: u32, added: &mut u32) -> u32 {
        self.0
            .entry(confirm, |entry| entry.matches(confirm, len as usize), |entry| entry.table_hash())
            .or_insert_with(|| fresh_entry(keyed, added, confirm, len))
            .get()
            .global_index()
    }
}

/// A vacant hash entry follows all keys and the earlier distinct names.
#[inline]
fn fresh_entry(keyed: u32, unkeyed: &mut u32, confirm: u64, len: u32) -> ShardEntry {
    let local = keyed + *unkeyed;
    *unkeyed += 1;
    ShardEntry::new(confirm, len, local)
}

/// Both kinds of names occupy one contiguous region per shard. Use
/// its checked exclusive end as the next shard's first global ID.
#[inline]
fn global_bases<T>(numbered: &[(u32, u32, T)], bases: &mut [u32]) -> Option<u32> {
    let mut total = 0u32;
    let mut i = 0;
    while i < numbered.len() {
        let (keyed, unkeyed, _) = numbered[i];
        bases[i] = total;
        total = total.checked_add(keyed)?.checked_add(unkeyed)?;
        i += 1;
    }
    Some(total)
}

#[cfg(test)]
mod tests {
    use super::{
        FileRows, GsymMeta, KEYED, LinkStorage, NSHARDS, Occ, OccName, count_shards, global_bases, occurrence_key,
        scatter, scatter_batch, scatter_large, shard_offsets,
    };
    fn read(occ: &Occ) -> (u32, bool, usize, u64) {
        let OccName::Original { len, confirm } = occ.name() else { panic!("unexpected wrapped name") };
        (occ.sym, occ.keyed(), len, confirm)
    }

    #[test]
    fn adjacent_files_share_shards_and_keep_separate_symbol_slots() {
        let storage = LinkStorage::new();
        // Empty files at both ends and two empty files between runs.
        let lengths = [0, 29, 1, 0, 0, 70, 32, 0];
        let files: Vec<Vec<_>> = lengths
            .into_iter()
            .enumerate()
            .map(|(i, n)| {
                (0..n)
                    .map(|j| GsymMeta {
                        h: ((i + 7 * j) % NSHARDS) as u64,
                        c: (i * 100 + j) as u64,
                        len: (j + 1) as u32,
                        flags: 0,
                    })
                    .collect()
            })
            .collect();
        let file = |i: usize| FileRows {
            metas: files[i].as_slice(),
            sketches: None,
            first: 7 * i,
            key_of: move |row: Option<usize>, _| if row.unwrap().is_multiple_of(3) { (i + 1) as u32 } else { 0 },
        };
        let batch = storage.with_arena(|arena| scatter_batch(arena, files.len(), file));
        let mut next = [0; NSHARDS];
        for (i, ((all, lo, hi), (_, unkeyed, slots))) in batch.iter().enumerate() {
            let mut rows = file(i);
            let n = lengths[i];
            let expected = storage.slice_zeroed::<Occ>(n);
            let mut keys = vec![0; n];
            let offsets = shard_offsets(&count_shards(&mut rows, n));
            let mask = scatter(&mut rows, n, &offsets, expected, &mut keys);
            assert_eq!((*unkeyed, &slots[..]), (mask, &keys[..]));
            if i == 0 {
                next.copy_from_slice(&lo[..NSHARDS]);
            }
            assert_eq!(&lo[..NSHARDS], &next);
            for (s, end) in next.iter_mut().enumerate() {
                let actual = &all[*end as usize..hi[s] as usize];
                let single = &expected[offsets[s] as usize..offsets[s + 1] as usize];
                assert!(actual.iter().map(read).eq(single.iter().map(read)));
                *end = hi[s];
            }
        }
        let first = batch[0].0.1;
        assert_eq!(first[0], 0);
        assert_eq!(&first[1..], &next);
        assert_eq!(next[NSHARDS - 1] as usize, lengths.iter().sum::<usize>());
    }

    #[test]
    fn large_object_matches_serial_shard_order_and_key_slots() {
        // Some shards are empty. Unkeyed names occur in separate runs,
        // including the short last run. Keys need whole-file row numbers.
        let n = (1 << 16) + 7;
        let metas: Vec<_> =
            (0..n).map(|i| GsymMeta { h: (i % 7) as u64, c: (i % 251) as u64, len: 5, flags: 0 }).collect();
        let key_of = |row: Option<usize>, _| match row.unwrap() {
            0 | 32_768 | 65_538 => 0,
            row => row as u32 + 1,
        };
        let mut rows = FileRows { metas: &metas, sketches: None, first: 23, key_of };
        let storage = LinkStorage::new();
        let serial = storage.slice_zeroed::<Occ>(n);
        let mut slots = vec![0; n];
        let offsets = shard_offsets(&count_shards(&mut rows, n));
        let mask = scatter(&mut rows, n, &offsets, serial, &mut slots);
        let parallel = storage.slice_zeroed::<Occ>(n);
        let mut keys = vec![0; n];
        let result = bald_test_support_par::par(|par| scatter_large(par, &rows, parallel, &mut keys));
        assert_eq!(result, (offsets, mask));
        assert_eq!(keys, slots);
        for (a, b) in serial.iter().zip(parallel) {
            assert_eq!(read(a), read(b));
        }
    }

    #[test]
    fn only_nonempty_names_in_the_partition_use_keys() {
        let seen = [7, 9, 11];
        let skip = || panic!("unexpected table probe");
        assert_eq!(occurrence_key(Some(&[]), 2, 0, &seen, skip), None);
        assert_eq!(occurrence_key(Some(&[]), 2, 4, &seen[..0], skip), None);
        for flags in 0..4 {
            let rows = [flags, 12 | flags];
            assert_eq!(occurrence_key(Some(&rows), 1, 4, &seen, skip), Some((&11, 3)));
            assert_eq!(occurrence_key(Some(&rows), 0, 4, &seen, || 1), Some((&7, 1)));
        }
        assert_eq!(occurrence_key(None, 3, 4, &seen, || 2), Some((&9, 2)));
        assert_eq!(occurrence_key(None, 3, 4, &seen, || 0), None);
        assert_eq!(occurrence_key(Some(&[16]), 0, 4, &seen, skip), None);
    }

    #[test]
    #[should_panic(expected = "archive-name table key exceeds the slot encoding")]
    fn tag_bit_is_reserved_even_when_the_key_would_be_out_of_range() {
        occurrence_key(None, 0, 1, &[0], || KEYED as usize);
    }

    #[test]
    fn both_kinds_of_name_contribute_to_shard_boundaries() {
        let numbered = [(3, 5, ()), (0, 0, ()), (0, 1, ()), (u32::MAX - 9, 0, ())];
        let mut bases = [u32::MAX; 4];
        assert_eq!(global_bases(&numbered, &mut bases), Some(u32::MAX));
        assert_eq!(bases, [0, 8, 8, 9]);
    }

    #[test]
    fn reject_overflow_in_either_part_of_a_shard() {
        for (keyed, unkeyed) in [(9, 0), (8, 1), (0, 9)] {
            let mut bases = [123; 3];
            let numbered = [(0, u32::MAX - 8, ()), (keyed, unkeyed, ()), (1, 1, ())];
            assert_eq!(global_bases(&numbered, &mut bases), None);
            assert_eq!(bases, [0, u32::MAX - 8, 123]);
        }
    }
}
