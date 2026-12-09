//! `ResolveMid` from the names archive selection already resolved (Wild's
//! one map, rewrite stage "one resolution"): the one-pass extraction
//! publishes, for every row of every live input, the key of its name in
//! the extraction's map (`bald_resolve_name_keys::publish_words`), and the
//! map itself as a key probe. Rows with a key need no hashing here: a
//! name's facts are folded into per-key atomics in one pass over the rows,
//! names are numbered in key order (the keys that occur), and a plain name's
//! record comes from its one definition. Only rows the map lacks (names no
//! archive member defines) go through a small table, in input order, and
//! only flagged names replay the walk's rules over their occurrences.
use bald_elf_types::{EM_AARCH64, EM_RISCV, STB_GNU_UNIQUE, STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_global_record::PositionalHistory;
use bald_global_table::{Global, GlobalTable};
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::{FileRef, GlobalId, NAME_SHARDS};
use bald_resolve_names::{KEY_WORD, KeyedNames, Shard, ShardEntry};
use bald_resolve_replay::{
    Fact, NO_FACT, NO_POSITION, Occurrence, Replayed, dropped, excludes, plain, plain_of, position, row_name,
};
use bald_resolve_shard_state::ShardOut;
use bald_resolve_shards::{ResolveMid, ResolvePolicy};
use rayon::prelude::*;
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, Ordering::Relaxed};

/// Rows ahead whose per-key cell the fold prefetches.
const AHEAD: usize = 16;

/// Per-key folds, zeroed memory meaning "none": positions are link-wide
/// row numbers (`Rows`), stored complemented so `fetch_max` keeps the
/// smallest. A definition's fold touches one cell, a reference's two.
struct Keys {
    /// The key's first row (link-wide, complemented as `keep_least`), or
    /// zero: names are numbered by first occurrence, as the walk numbers them.
    first: Vec<AtomicU32>,
    defs: Vec<DefCell>,
    refs: Vec<RefCell>,
}

/// A name's definitions, and what its records need from the one there is
/// (written by that definition's row, so read only when it is the one).
#[repr(C, align(16))]
struct DefCell {
    first_def: AtomicU32,
    /// The definition's name, in its file's string table.
    name: AtomicU32,
    /// The name's length (zero for an empty or unreadable one), below
    /// `1 << 24`, then weak binding (bit 24) and visibility (bits 25-26).
    len: AtomicU32,
    /// Whether a second definition (or a special one) came.
    more: AtomicU8,
    /// Whether the name replays: a special row (COMMON, TLS, UNIQUE,
    /// variant calling convention), a dropped copy, or a long name.
    flag: AtomicU8,
    visibility: AtomicU8,
}

/// A name's first reference with its type (`row << 4 | type`, high half)
/// and first strong reference (low half), both complemented, folded by one
/// compare-and-swap; and its first typed reference.
#[repr(C, align(16))]
struct RefCell {
    first: AtomicU64,
    typed: AtomicU32,
}

/// Keep, per half of `cell`, the smaller of it and `(first, strong)`'s
/// (`strong` zero for none), each complemented as `keep_least`.
#[inline]
fn keep_least_pair(cell: &AtomicU64, first: u32, strong: Option<u32>) {
    let mine = u64::from(!first) << 32 | strong.map_or(0, |at| u64::from(!at));
    let merge = |old: u64| (old >> 32).max(mine >> 32) << 32 | (old & 0xffff_ffff).max(mine & 0xffff_ffff);
    let old = cell.load(Relaxed);
    if merge(old) != old {
        let _ = cell.try_update(Relaxed, Relaxed, |old| (merge(old) != old).then(|| merge(old)));
    }
}

#[derive(Default, Clone, Copy)]
#[repr(C, align(16))]
struct Zero([u64; 2]);

/// Link-wide row numbers: each file's rows follow the previous file's.
struct Rows {
    base: Vec<u32>,
    /// Per `1 << CHUNK_BITS` rows, the file holding the first.
    chunk_file: Vec<u32>,
}

const CHUNK_BITS: u32 = 10;

impl Rows {
    /// None past `1 << 28` rows (a reference's row shares a word with its
    /// type).
    fn new(files: &[FileRef<'_>]) -> Option<Self> {
        let mut base = Vec::with_capacity(files.len() + 1);
        let mut total = 0u32;
        for file in files {
            base.push(total);
            total = total.checked_add(u32::try_from(file.gsym_meta_all().len()).ok()?)?;
        }
        if total >= 1 << 28 {
            return None;
        }
        base.push(total);
        let chunk_file =
            (0..=(total >> CHUNK_BITS) + 1).map(|chunk| Self::file_in(&base, 0, chunk << CHUNK_BITS)).collect();
        Some(Self { base, chunk_file })
    }
    #[inline]
    fn file_in(base: &[u32], from: usize, row: u32) -> u32 {
        (from + base[from..].partition_point(|&start| start <= row)).saturating_sub(1).min(base.len() - 2) as u32
    }
    /// The input position of link-wide row `row`.
    #[inline]
    fn position(&self, row: u32) -> u64 {
        let chunk = (row >> CHUNK_BITS) as usize;
        let (low, high) = (self.chunk_file[chunk] as usize, self.chunk_file[chunk + 1] as usize);
        let file = low + self.base[low..=high + 1].partition_point(|&start| start <= row) - 1;
        position(file, (row - self.base[file]) as usize)
    }
}

/// `len` zeroed atomics of `T` (one byte or one word), zeroed in parallel:
/// the allocator clears large recycled blocks on one thread.
fn zeroed<T: Zeroed + Send>(len: usize) -> Vec<T> {
    let mut plain: Vec<T::Plain> = Vec::with_capacity(len);
    plain.spare_capacity_mut().par_chunks_mut(1 << 16).for_each(|chunk| {
        for slot in chunk {
            slot.write(T::Plain::default());
        }
    });
    // SAFETY: every slot below `len` was written above.
    unsafe { plain.set_len(len) };
    let mut plain = std::mem::ManuallyDrop::new(plain);
    // SAFETY: `T` has `T::Plain`'s size and alignment (`Zeroed`), and zero is
    // a valid value of both; the allocation moves over unchanged.
    unsafe { Vec::from_raw_parts(plain.as_mut_ptr().cast::<T>(), plain.len(), plain.capacity()) }
}

/// An atomic with a plain twin of its layout, zero meaning zero.
///
/// # Safety
/// `Plain` has `Self`'s size and alignment.
unsafe trait Zeroed {
    type Plain: Default + Clone + Send;
}
// SAFETY: AtomicU8 has u8's layout.
unsafe impl Zeroed for AtomicU8 {
    type Plain = u8;
}
// SAFETY: AtomicU32 has u32's layout.
unsafe impl Zeroed for AtomicU32 {
    type Plain = u32;
}
// SAFETY: both are 16 bytes aligned to 16, of atomics zero is valid for.
unsafe impl Zeroed for DefCell {
    type Plain = Zero;
}
// SAFETY: as above.
unsafe impl Zeroed for RefCell {
    type Plain = Zero;
}
const _: () = assert!(size_of::<DefCell>() == size_of::<Zero>() && size_of::<RefCell>() == size_of::<Zero>());

#[inline]
fn keep_least(cell: &AtomicU32, key: u32) {
    if cell.load(Relaxed) < !key {
        cell.fetch_max(!key, Relaxed);
    }
}

#[inline]
fn least(cell: &AtomicU32) -> Option<u32> {
    match cell.load(Relaxed) {
        0 => None,
        complement => Some(!complement),
    }
}

/// How a row takes part in its name's resolution.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Def,
    Ref,
    /// A row that makes its name replay: a special definition or
    /// reference, or a dropped definition.
    Flag {
        def: bool,
    },
}

#[inline]
fn kind(file: FileRef<'_>, row: usize, (mask, excludes): (Option<&[bool]>, bool)) -> Kind {
    let index = file.first_global + row;
    let symbol = &file.symbols[index];
    let special = symbol.is_common()
        || symbol.sym_type() == STT_TLS
        || symbol.binding() == STB_GNU_UNIQUE
        || (matches!(file.e_machine, EM_AARCH64 | EM_RISCV) && symbol.st_other & 0x80 != 0);
    match (symbol.is_undef(), special) {
        (true, false) => Kind::Ref,
        (true, true) => Kind::Flag { def: false },
        _ if dropped(file, index, mask, excludes) => Kind::Flag { def: false },
        (false, special) if special => Kind::Flag { def: true },
        _ => Kind::Def,
    }
}

/// Per name shard: where its names start in the unkeyed list, and each
/// file's rows' local indices.
type ShardLocals = (u32, Vec<Vec<u32>>);
/// A file's first occurrences per shard, and each (shard, name) in row order.
type Firsts = ([u32; NAME_SHARDS], Vec<(u8, u32)>);

/// Every name's global, as the walk numbers them: shard by shard (by name
/// hash), each shard's names in the order they first occur. Returns each
/// key's global (`u32::MAX` for none) and each unkeyed name's.
fn number(
    files: &[FileRef<'_>],
    words: &[&[u32]],
    (link_rows, first): (&Rows, &[AtomicU32]),
    (unkeyed, shard_locals): (&[Unkeyed], &[ShardLocals]),
) -> (Vec<u32>, Vec<u32>) {
    // Per file, its rows that are a name's first occurrence (a key, or
    // `UNKEYED` and an index into `unkeyed`) with their shard, in row order.
    const UNKEYED: u32 = 1 << 31;
    let firsts: Vec<Firsts> = (files.par_iter().zip(words).enumerate())
        .map(|(index, (&file, words))| {
            let meta = file.gsym_meta_all();
            let mut counts = [0u32; NAME_SHARDS];
            let mut found = Vec::new();
            let mut cursors = [0usize; NAME_SHARDS];
            for (row, &word) in words.iter().enumerate() {
                let at = link_rows.base[index] + row as u32;
                let shard = (meta[row].h as usize) & (NAME_SHARDS - 1);
                let name = match (word as usize >> 2).checked_sub(1) {
                    Some(key) => (least(&first[key]) == Some(at)).then_some(key as u32),
                    None => {
                        let (start, locals) = &shard_locals[shard];
                        let name = start + locals[index][cursors[shard]];
                        cursors[shard] += 1;
                        (unkeyed[name as usize].first == at).then_some(UNKEYED | name)
                    }
                };
                if let Some(name) = name {
                    counts[shard] += 1;
                    found.push((shard as u8, name));
                }
            }
            (counts, found)
        })
        .collect();
    // Each file's first global per shard.
    let mut next = [0u32; NAME_SHARDS];
    let mut base = 0u32;
    for (shard, next) in next.iter_mut().enumerate() {
        *next = base;
        base += firsts.iter().map(|(counts, _)| counts[shard]).sum::<u32>();
    }
    let starts: Vec<[u32; NAME_SHARDS]> = firsts
        .iter()
        .map(|(counts, _)| {
            let start = next;
            for (next, count) in next.iter_mut().zip(counts) {
                *next += count;
            }
            start
        })
        .collect();
    let mut key_ids = vec![u32::MAX; first.len()];
    let mut unkeyed_ids = vec![0u32; unkeyed.len()];
    let (key_out, unkeyed_out) =
        (bald_parallel_write::SharedMut::new(&mut key_ids), bald_parallel_write::SharedMut::new(&mut unkeyed_ids));
    firsts.par_iter().zip(&starts).for_each(|((_, found), start)| {
        let mut next = *start;
        for &(shard, name) in found {
            let id = next[shard as usize];
            next[shard as usize] += 1;
            // SAFETY: a name has one first occurrence, so one write each.
            unsafe {
                if name & UNKEYED != 0 {
                    unkeyed_out.write((name & !UNKEYED) as usize, id);
                } else {
                    key_out.write(name as usize, id);
                }
            }
        }
    });
    (key_ids, unkeyed_ids)
}

/// One name the map lacks, numbered in first-occurrence order in its shard.
struct Unkeyed {
    first_def: u64,
    /// Its first row, link-wide.
    first: u32,
    defs: u8,
    flag: bool,
    fact: Fact,
}

/// Fold `(file, row)` into `name`, the walk's way in input order.
fn fold_unkeyed(
    name: &mut Unkeyed,
    file: FileRef<'_>,
    (index, row): (usize, usize),
    bits: (Option<&[bool]>, bool),
    lld: bool,
) {
    let at = position(index, row);
    match kind(file, row, bits) {
        Kind::Def => {
            name.first_def = name.first_def.min(at);
            name.defs = name.defs.saturating_add(1);
        }
        Kind::Flag { def } => {
            if def {
                name.first_def = name.first_def.min(at);
            }
            name.flag = true;
        }
        Kind::Ref => {
            let symbol = &file.symbols[file.first_global + row];
            let kind = u64::from(symbol.sym_type() & 15);
            let fact = &mut name.fact;
            if symbol.binding() != STB_WEAK && fact.strong == NO_POSITION {
                fact.strong = at;
            }
            if fact.first == NO_POSITION {
                fact.first = (at << 4) | kind;
            }
            if !lld && symbol.sym_type() != STT_NOTYPE && fact.typed == NO_POSITION {
                fact.typed = (at << 4) | kind;
            }
            let visibility = symbol.st_other & 3;
            if visibility != 0 {
                fact.visibility = fact.visibility.max(bald_resolve_replay::strength(visibility));
            }
        }
    }
}

/// Whether `resolve_mid` can resolve these files: one-pass selection
/// published every input's row keys and the rows fit its positions. Checked
/// before choosing it, so a link never falls back halfway (the fallback
/// would number globals another way).
pub fn ready(storage: &LinkStorage, files: &[FileRef<'_>]) -> bool {
    let metadata = files.iter().map(|file| (file.gsym_meta_all().as_ptr() as usize, file.gsym_meta_all().len()));
    bald_resolve_name_keys::probe(storage).is_some()
        && bald_resolve_name_keys::rows32(storage, metadata).is_some_and(|(_, rows)| {
            rows.iter().zip(files).all(|(rows, file)| rows.is_some() || file.gsym_meta_all().is_empty())
        })
        && Rows::new(files).is_some()
}

/// Phases 1-2 of resolution from the extraction's published names, or
/// None when they do not cover this link (no one-pass extraction, an input
/// without rows, or more than an eighth of the rows outside the map).
#[expect(clippy::too_many_lines, reason = "one resolution, read top to bottom")]
pub fn resolve_mid<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    policy: ResolvePolicy<'_>,
    forced: &[&[u8]],
) -> Option<ResolveMid<'link>> {
    let probe = bald_resolve_name_keys::probe(storage)?;
    let metadata = files.iter().map(|file| (file.gsym_meta_all().as_ptr() as usize, file.gsym_meta_all().len()));
    let (bound, published) = bald_resolve_name_keys::rows32(storage, metadata)?;
    let words: Vec<&[u32]> = published
        .into_iter()
        .zip(files)
        .map(|(rows, file)| rows.or_else(|| file.gsym_meta_all().is_empty().then_some(&[][..])))
        .collect::<Option<_>>()?;
    let key_count = (bound >> 2).saturating_sub(1);
    let lld = policy.lld_duplicates;
    // Under lld's rules a plain defined name's consumers read no reference
    // fact (its first strong reference, type or plain-reference bit, nor a
    // demand), but for `-u` names (flagged below): references only mark
    // their name and fold their visibility.
    let facts = !lld;
    let link_rows = Rows::new(files)?;
    let keys = Keys {
        first: zeroed(key_count),
        defs: zeroed(key_count),
        refs: if facts { zeroed(key_count) } else { Vec::new() },
    };
    // With `def_sections`, a plain name's section + 1, from its one
    // definition's row while the fold has its symbol at hand.
    let sections: Vec<AtomicU32> = if policy.def_sections && !facts { zeroed(key_count) } else { Vec::new() };
    let policy_bits = |index: usize| {
        (discarded.get(index).and_then(Option::as_deref), excludes(files[index], policy.relocatable, lld))
    };
    // Every keyed row folds into its name; the others are listed.
    let unkeyed_rows: Vec<Vec<u32>> = (files.par_iter().zip(&words).enumerate())
        .map(|(index, (&file, words))| {
            let bits = policy_bits(index);
            let mut unkeyed = Vec::new();
            for (row, &word) in words.iter().enumerate() {
                // The cell of a row ahead, fetched while this one folds.
                if let Some(ahead) = words.get(row + AHEAD).and_then(|&word| (word as usize >> 2).checked_sub(1)) {
                    bald_parallel_write::prefetch_read(&keys.defs[ahead]);
                }
                let Some(key) = (word as usize >> 2).checked_sub(1) else {
                    unkeyed.push(row as u32);
                    continue;
                };
                let cell = &keys.defs[key];
                let at = link_rows.base[index] + row as u32;
                keep_least(&keys.first[key], at);
                match kind(file, row, bits) {
                    Kind::Def => {
                        // The first definition here writes the name; any
                        // other finds it (or a smaller one) and marks more.
                        let held = cell.first_def.load(Relaxed);
                        let before =
                            if held == 0 || held < !at { cell.first_def.fetch_max(!at, Relaxed) } else { held };
                        if before != 0 {
                            if cell.more.load(Relaxed) == 0 {
                                cell.more.store(1, Relaxed);
                            }
                        } else {
                            let name = row_name(file, row);
                            let symbol = &file.symbols[file.first_global + row];
                            if let Some(slot) = sections.get(key) {
                                let section = file.sym_real_section(file.first_global + row);
                                slot.store(section.map_or(0, |section| section.get() + 1), Relaxed);
                            }
                            let bits = u32::from(symbol.binding() == STB_WEAK) | u32::from(symbol.st_other & 3) << 1;
                            match u32::try_from(name.len()) {
                                Ok(len) if len < 1 << 24 => {
                                    // Under lld's rules a plain record decodes its name from
                                    // the symbol: keep the definition's file instead.
                                    cell.name.store(if facts { symbol.st_name } else { index as u32 }, Relaxed);
                                    cell.len.store(len | bits << 24, Relaxed);
                                }
                                _ => cell.flag.store(1, Relaxed),
                            }
                        }
                    }
                    Kind::Flag { def } => {
                        if def {
                            keep_least(&cell.first_def, at);
                        }
                        cell.flag.store(1, Relaxed);
                    }
                    Kind::Ref if !facts => {
                        let visibility = file.symbols[file.first_global + row].st_other & 3;
                        if visibility != 0 {
                            cell.visibility.fetch_max(bald_resolve_replay::strength(visibility), Relaxed);
                        }
                    }
                    Kind::Ref => {
                        let symbol = &file.symbols[file.first_global + row];
                        let kind = u32::from(symbol.sym_type() & 15);
                        let refs = &keys.refs[key];
                        keep_least_pair(&refs.first, (at << 4) | kind, (symbol.binding() != STB_WEAK).then_some(at));
                        if !lld && symbol.sym_type() != STT_NOTYPE {
                            keep_least(&refs.typed, (at << 4) | kind);
                        }
                        let visibility = symbol.st_other & 3;
                        if visibility != 0 {
                            keys.defs[key].visibility.fetch_max(bald_resolve_replay::strength(visibility), Relaxed);
                        }
                    }
                }
            }
            unkeyed
        })
        .collect();
    // A `-u` name keeps its first strong reference (`force_names` reads it).
    if !facts {
        let hash_keys = storage.name_hash().keys();
        for name in forced {
            let confirm = bald_input_name::name_confirm(hash_keys, name);
            if let Some(key) = probe.key(bald_input_name::name_bytes_hash(name), confirm, name.len()) {
                keys.defs[key - 1].flag.store(1, Relaxed);
            }
        }
    }
    let unkeyed_count: usize = unkeyed_rows.iter().map(Vec::len).sum();
    // Which keys occur, per word of keys.
    let word_bits: Vec<u64> = keys
        .first
        .par_chunks(KEY_WORD)
        .map(|first| {
            first.iter().enumerate().fold(0u64, |bits, (bit, cell)| bits | u64::from(cell.load(Relaxed) != 0) << bit)
        })
        .collect();
    let keyed_globals: u32 = word_bits.iter().map(|bits| bits.count_ones()).sum();
    // Names the map lacks, per name shard in input order.
    let shards: Vec<(Shard, Vec<Unkeyed>, Vec<Vec<u32>>)> = (0..NAME_SHARDS)
        .into_par_iter()
        .map(|shard| {
            let mut map = Shard::new_in(ArenaAlloc::new(storage));
            let mut names: Vec<Unkeyed> = Vec::new();
            if unkeyed_count == 0 {
                return (map, names, Vec::new());
            }
            let locals = (files.iter().zip(&unkeyed_rows).enumerate())
                .map(|(index, (&file, list))| {
                    let meta = file.gsym_meta_all();
                    let mut locals = Vec::new();
                    for &row in list {
                        let m = &meta[row as usize];
                        if (m.h as usize) & (NAME_SHARDS - 1) != shard {
                            continue;
                        }
                        let local = match map.find(m.c, |entry| entry.matches(m.c, m.len as usize)) {
                            Some(entry) => entry.global_index(),
                            None => {
                                let local = names.len() as u32;
                                map.insert_unique(m.c, ShardEntry::new(m.c, m.len, local), ShardEntry::table_hash);
                                names.push(Unkeyed {
                                    first_def: NO_POSITION,
                                    first: link_rows.base[index] + row,
                                    defs: 0,
                                    flag: false,
                                    fact: NO_FACT,
                                });
                                local
                            }
                        };
                        fold_unkeyed(&mut names[local as usize], file, (index, row as usize), policy_bits(index), lld);
                        locals.push(local);
                    }
                    locals
                })
                .collect();
            (map, names, locals)
        })
        .collect();
    let mut maps: Vec<Shard> = Vec::with_capacity(NAME_SHARDS);
    let mut unkeyed: Vec<Unkeyed> = Vec::new();
    // Per shard, where its names start in `unkeyed`, and each file's locals.
    let mut shard_locals: Vec<ShardLocals> = Vec::with_capacity(NAME_SHARDS);
    for (map, names, locals) in shards {
        maps.push(map);
        shard_locals.push((unkeyed.len() as u32, locals));
        unkeyed.extend(names);
    }
    let total = keyed_globals as usize + unkeyed.len();
    let (key_ids, unkeyed_ids) = number(files, &words, (&link_rows, &keys.first), (&unkeyed, &shard_locals));
    for (map, (start, _)) in maps.iter_mut().zip(&shard_locals) {
        map.iter_mut().for_each(|entry| entry.set_global(unkeyed_ids[(start + entry.global_index()) as usize]));
    }
    let global_of = |key: usize| key_ids[key];
    let flagged_key = |key: usize| {
        let cell = &keys.defs[key];
        cell.flag.load(Relaxed) != 0 || cell.more.load(Relaxed) != 0 || cell.first_def.load(Relaxed) == 0
    };
    let flagged_unkeyed = |local: usize| unkeyed[local].flag || unkeyed[local].defs != 1;
    // Every row's global; every flagged name's rows.
    let mut slots: Vec<&'link mut [u32]> = files
        .par_iter()
        .map(|file| storage.with_arena(|arena| arena.slice_zeroed::<u32>(file.gsym_meta_all().len())))
        .collect();
    let mut occurrences: Vec<Occurrence> = (slots.par_iter_mut().zip(&words).enumerate())
        .flat_map_iter(|(index, (slots, words))| {
            let mut flagged = Vec::new();
            let meta = files[index].gsym_meta_all();
            let mut cursors = [0usize; NAME_SHARDS];
            for (row, (slot, &word)) in slots.iter_mut().zip(words.iter()).enumerate() {
                let (global, replays) = match (word as usize >> 2).checked_sub(1) {
                    Some(key) => (global_of(key), flagged_key(key)),
                    None => {
                        let shard = (meta[row].h as usize) & (NAME_SHARDS - 1);
                        let (start, locals) = &shard_locals[shard];
                        let name = (start + locals[index][cursors[shard]]) as usize;
                        cursors[shard] += 1;
                        (unkeyed_ids[name], flagged_unkeyed(name))
                    }
                };
                *slot = global;
                if replays {
                    flagged.push(Occurrence { global, file: index as u32, row: row as u32 });
                }
            }
            flagged
        })
        .collect();
    occurrences.par_sort_unstable_by_key(|occurrence| (occurrence.global, occurrence.file, occurrence.row));
    // Records: plain names from their definition, flagged ones replayed.
    let mut globals = GlobalTable::with_capacity(total + total / 64 + 4096);
    if !facts {
        globals.set_sources(
            files.iter().map(|file| bald_global_plain::Source { symbols: file.symbols, strtab: file.strtab }).collect(),
        );
    }
    let spare = globals.spare(total);
    let spare = &spare;
    let mut def_sections = vec![0u32; if sections.is_empty() { 0 } else { total }];
    let recorded = bald_parallel_write::SharedMut::new(&mut def_sections);
    let located = |at: u64| {
        ((at >> bald_resolve_replay::ROW_BITS) as usize, (at & ((1 << bald_resolve_replay::ROW_BITS) - 1)) as usize)
    };
    let record = |global: u32, first_def: u64, flagged: bool, fact: &Fact, demands: &mut Vec<PositionalHistory>| {
        if flagged || first_def == NO_POSITION {
            // The replay writes this record.
            return;
        }
        let (file_idx, row) = located(first_def);
        let mut g = Global::undefined(row_name(files[file_idx], row));
        plain(&mut g, files, file_idx, row, global, fact, lld, demands);
        // SAFETY: in the room, and this name's alone.
        unsafe { spare.write(global as usize, g) };
    };
    let mut history: Vec<PositionalHistory> = word_bits
        .par_iter()
        .enumerate()
        .with_min_len(256)
        .flat_map_iter(|(word, &bits)| {
            let mut demands = Vec::new();
            let mut remaining = bits;
            while remaining != 0 {
                let bit = remaining.trailing_zeros() as usize;
                remaining &= remaining - 1;
                let key = word * KEY_WORD + bit;
                let cell = &keys.defs[key];
                if flagged_key(key) {
                    continue;
                }
                let typed = |cell: &AtomicU32| {
                    least(cell).map_or(NO_POSITION, |at| link_rows.position(at >> 4) << 4 | u64::from(at & 15))
                };
                let fact = if !facts {
                    Fact { visibility: cell.visibility.load(Relaxed), ..NO_FACT }
                } else {
                    let refs = &keys.refs[key];
                    Fact {
                        strong: match refs.first.load(Relaxed) as u32 {
                            0 => NO_POSITION,
                            complement => link_rows.position(!complement),
                        },
                        first: match (refs.first.load(Relaxed) >> 32) as u32 {
                            0 => NO_POSITION,
                            complement => link_rows.position(!complement >> 4) << 4 | u64::from(!complement & 15),
                        },
                        typed: if lld { NO_POSITION } else { typed(&refs.typed) },
                        visibility: cell.visibility.load(Relaxed),
                    }
                };
                // One definition: its row left its file (or name) and bits here.
                let word = cell.len.load(Relaxed);
                let len = (word & ((1 << 24) - 1)) as usize;
                let (weak, other) = (word >> 24 & 1 != 0, (word >> 25) as u8 & 3);
                if !facts && len != 0 {
                    let file_idx = cell.name.load(Relaxed) as usize;
                    let first = least(&cell.first_def).expect("a plain name's definition");
                    let row = (first - link_rows.base[file_idx]) as usize;
                    // A plain global: its definition and a plain word.
                    let visibility = match fact.visibility {
                        0 => other,
                        refs => bald_resolve_replay::visibility_of(bald_resolve_replay::strength(other).max(refs)),
                    };
                    let def =
                        bald_global_record::Definition::Section(bald_input_types::InputSymbolId::from_usize_unchecked(
                            file_idx,
                            files[file_idx].first_global + row,
                        ));
                    let word = bald_global_plain::plain_word(weak, visibility, len).expect("a name under 16 MiB");
                    let global = global_of(key) as usize;
                    // SAFETY: in the room, this name's alone; a section
                    // definition of an input the table's sources cover.
                    unsafe { spare.write_plain(global, def, word) };
                    if let Some(section) = sections.get(key) {
                        // SAFETY: this name's slot alone, within `total`.
                        unsafe { recorded.write(global, section.load(Relaxed)) };
                    }
                    continue;
                }
                let def_at = least(&cell.first_def).map_or(NO_POSITION, |at| link_rows.position(at));
                let (file_idx, row) = located(def_at);
                let start = cell.name.load(Relaxed) as usize;
                let name: &'link [u8] =
                    if len == 0 { b"" } else { files[file_idx].strtab.get(start..start + len).unwrap_or(b"") };
                let mut g = Global::undefined(name);
                let at = (file_idx, files[file_idx].first_global + row, def_at);
                let global = global_of(key);
                plain_of(&mut g, at, (word >> 24 & 1 != 0, (word >> 25) as u8 & 3), global, &fact, lld, &mut demands);
                // SAFETY: in the room, and this name's alone.
                unsafe { spare.write(global as usize, g) };
            }
            demands
        })
        .collect();
    for (local, name) in unkeyed.iter().enumerate() {
        record(unkeyed_ids[local], name.first_def, flagged_unkeyed(local), &name.fact, &mut history);
    }
    let policy = &policy;
    let replayed: Vec<(u32, bool, Replayed<'link>)> = occurrences
        .par_chunk_by(|a, b| a.global == b.global)
        .map(|chunk| {
            let global = chunk[0].global;
            let mut replayed = bald_resolve_replay::replay::replay(files, discarded, policy, chunk);
            // SAFETY: in the room; each name's chunk is its own, and the
            // plain records above are done.
            unsafe { spare.write(global as usize, replayed.global) };
            let undefined = replayed.global.rank() == bald_global_record::RANK_UNDEF;
            replayed.global = Global::undefined(b"");
            (global, undefined, replayed)
        })
        .collect();
    // SAFETY: every name is plain (written above) or flagged, and every
    // flagged name has an occurrence, so its replay wrote it.
    unsafe { globals.assume_written(total) };
    let mut errors = Vec::new();
    let mut tls_candidates = Vec::new();
    let mut undefined = Vec::new();
    let mut saw_common = false;
    for (global, is_undefined, replayed) in replayed {
        if is_undefined {
            undefined.push(GlobalId::from_u32(global));
        }
        errors.extend(replayed.errors);
        history.extend(replayed.history);
        saw_common |= replayed.saw_common;
        if replayed.tls_candidate {
            tls_candidates.push(GlobalId::from_u32(global));
        }
    }
    let mut shard_out: Vec<ShardOut<'link>> = maps
        .into_iter()
        .map(|map| ShardOut {
            map,
            errors: Vec::new(),
            saw_common: false,
            positional_history: Vec::new(),
            undefined: Vec::new(),
            tls_candidates: Vec::new(),
            marker: std::marker::PhantomData,
        })
        .collect();
    let out = &mut shard_out[0];
    (out.errors, out.saw_common, out.positional_history) = (errors, saw_common, history);
    (out.undefined, out.tls_candidates) = (undefined, tls_candidates);
    Some(ResolveMid {
        name_hash_keys: storage.name_hash().keys(),
        globals,
        shard_out,
        file_globals: slots.into_iter().map(bytemuck::cast_slice_mut).collect(),
        errors: Vec::new(),
        keyed: Some(KeyedNames::from_ids(probe, key_ids)),
        def_sections,
    })
}
