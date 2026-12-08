//! Today's `ResolveMid` from Wild's symbol model (rewrite milestone 3,
//! first step): definitions go into the shard maps in input order; every
//! row finds its name by one lookup. A name with one plain definition takes
//! it, and its references only fold order-free facts (first strong
//! reference, first reference type, strictest visibility) into per-name
//! atomics. Only flagged names (several definitions, COMMON, UNIQUE, TLS,
//! variant calling conventions, discarded or excluded copies, no definition)
//! replay the shard walk over their own occurrences in input order.
//!
//! Globals are numbered by shard: every shard's defined names, in their
//! first definition's input order, then every shard's undefined names, in
//! their first occurrence's.
use bald_elf_types::{EM_AARCH64, EM_RISCV, SHF_EXCLUDE, STB_GNU_UNIQUE, STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_global_record::{Definition, PositionalHistory, RANK_STRONG, RANK_WEAK, StrongReference, TLS_PLAIN_REFERENCE};
use bald_global_table::{Global, GlobalTable};
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId, NAME_SHARDS};
use bald_resolve_names::{Shard, ShardEntry};
use bald_resolve_shard_state::ShardOut;
use bald_resolve_shards::{ResolveMid, ResolvePolicy};
use rayon::prelude::*;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};

pub mod compare;
mod replay;

const NSHARDS: usize = NAME_SHARDS;
const GROUP: usize = 64;
const ROW_BITS: u32 = 28;

#[inline]
fn shard_of(hash: u64) -> usize {
    (hash as usize) & (NSHARDS - 1)
}

/// An occurrence's input position; smaller is earlier.
#[inline]
fn position(file: usize, row: usize) -> u64 {
    debug_assert!(row < 1 << ROW_BITS);
    ((file as u64) << ROW_BITS) | row as u64
}

/// Whether a defined row is no definition at all for resolution: its
/// section was discarded with a COMDAT group or by `SHF_EXCLUDE`.
#[inline]
pub(crate) fn dropped(file: FileRef<'_>, symbol: usize, mask: Option<&[bool]>, excludes: bool) -> bool {
    (mask.is_some() || excludes)
        && file.sym_real_section(symbol).is_some_and(|section| {
            mask.is_some_and(|mask| mask[section.index()])
                || (excludes && file.sections[section.index()].sh_flags & SHF_EXCLUDE != 0)
        })
}

#[inline]
pub(crate) fn excludes(file: FileRef<'_>, relocatable: bool, lld: bool) -> bool {
    !relocatable && file.section_features.has_excluded(lld)
}

/// The name of a global row; empty for an empty or unreadable one.
#[inline]
pub(crate) fn row_name<'link>(file: FileRef<'link>, row: usize) -> &'link [u8] {
    let len = file.gsym_meta_all()[row].len as usize;
    if len == 0 {
        return b"";
    }
    let start = file.symbols[file.first_global + row].st_name as usize;
    file.strtab.get(start..start + len).unwrap_or(b"")
}

/// A definition row: name identity, file, row, and whether its name
/// needs the replay.
type Def = (u64, u32, u32, u32, bool);
/// Per shard, a group's kept definitions and its names' flagging rows.
type GroupLists = (Vec<Vec<Def>>, Vec<Vec<(u64, u32)>>);
/// A group's flagged-name rows and unresolved rows (file, row, shard).
type GroupRows = (Vec<Occurrence>, Vec<(u32, u32, u8)>);

struct ShardNames {
    table: Shard,
    /// Per defined name (local index): its first definition (file, row).
    first: Vec<(u32, u32)>,
    /// Per defined name: whether it replays.
    flagged: Vec<bool>,
    /// Per group of inputs, each kept definition's local index, in the
    /// order the group listed them.
    locals: Vec<Vec<u32>>,
}

/// Per defined name, the order-free facts its references contribute. Each
/// word holds the complement of the smallest key seen, so zeroed memory is
/// "none" and `fetch_max` keeps the smallest.
struct Facts {
    /// Per defined name, side by side (one cache line for both): the first
    /// strong reference's position and the first reference's (position, type).
    pairs: Vec<AtomicU64>,
    /// GNU only: the first typed reference's (position, type).
    typed: Vec<AtomicU64>,
    /// The strictest reference visibility, as `strength`.
    visibility: Vec<AtomicU8>,
}

fn zeroed_bytes(len: usize) -> Vec<AtomicU8> {
    let mut bytes = std::mem::ManuallyDrop::new(vec![0u8; len]);
    // SAFETY: AtomicU8 has u8's size and alignment, and zero is valid for both.
    unsafe { Vec::from_raw_parts(bytes.as_mut_ptr().cast::<AtomicU8>(), bytes.len(), bytes.capacity()) }
}

fn zeroed_atomics(len: usize) -> Vec<AtomicU64> {
    let mut words = std::mem::ManuallyDrop::new(vec![0u64; len]);
    // SAFETY: AtomicU64 has u64's size and alignment, and zero is a valid
    // value of both; the allocation moves into the new vector unchanged.
    unsafe { Vec::from_raw_parts(words.as_mut_ptr().cast::<AtomicU64>(), words.len(), words.capacity()) }
}

#[inline]
fn keep_least(cell: &AtomicU64, key: u64) {
    let complement = !key;
    if cell.load(Ordering::Relaxed) < complement {
        cell.fetch_max(complement, Ordering::Relaxed);
    }
}

#[inline]
fn least(cell: &AtomicU64) -> Option<u64> {
    match cell.load(Ordering::Relaxed) {
        0 => None,
        complement => Some(!complement),
    }
}

/// One row of a replayed name.
pub(crate) struct Occurrence {
    pub global: u32,
    pub file: u32,
    pub row: u32,
}

/// What a replayed name contributes to `ResolveMid`.
pub(crate) struct Replayed<'link> {
    pub global: Global<'link>,
    pub errors: Vec<bald_args_diagnostics::ResolveError>,
    pub history: Vec<PositionalHistory>,
    pub tls_candidate: bool,
    pub saw_common: bool,
}

/// Phases 1-2 of resolution through the symbol db.
pub fn resolve_mid<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    finish(front(storage, files, discarded, policy.relocatable, policy.lld_duplicates), files, discarded, policy)
}

/// Every name numbered and every row's global known; what remains needs
/// the diagnostics policy (flagged names' replay) or builds the records.
pub struct Front<'link> {
    storage: &'link LinkStorage,
    shards: Vec<ShardNames>,
    def_base: [u32; NSHARDS],
    defined: u32,
    total: u32,
    facts: Facts,
    slots: Vec<&'link mut [u32]>,
    occurrences: Vec<Occurrence>,
    lld: bool,
}

/// The part of `resolve_mid` that needs only the inputs and the COMDAT
/// masks, so it can run beside other work.
pub fn front<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    relocatable: bool,
    lld: bool,
) -> Front<'link> {
    // Definitions and flagging rows per group of inputs, by shard, in input order.
    let groups: Vec<GroupLists> = (0..files.len().div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let files_here = &files[group * GROUP..((group + 1) * GROUP).min(files.len())];
            let rows: usize = files_here.iter().map(|file| file.gsym_meta_all().len()).sum();
            let estimate = rows / NSHARDS + rows / (NSHARDS * 4) + 16;
            let mut defs: Vec<Vec<Def>> = (0..NSHARDS).map(|_| Vec::with_capacity(estimate)).collect();
            let mut flags: Vec<Vec<(u64, u32)>> = (0..NSHARDS).map(|_| Vec::new()).collect();
            for (offset, &file) in files_here.iter().enumerate() {
                let index = group * GROUP + offset;
                let mask = discarded.get(index).and_then(Option::as_deref);
                let excludes = excludes(file, relocatable, lld);
                let variant = matches!(file.e_machine, EM_AARCH64 | EM_RISCV);
                let first = file.first_global.min(file.symbols.len());
                for (row, (symbol, m)) in file.symbols[first..].iter().zip(file.gsym_meta_all()).enumerate() {
                    let special = symbol.is_common()
                        || symbol.sym_type() == STT_TLS
                        || symbol.binding() == STB_GNU_UNIQUE
                        || (variant && symbol.st_other & 0x80 != 0);
                    let shard = shard_of(m.h);
                    if symbol.is_undef() {
                        if special {
                            flags[shard].push((m.c, m.len));
                        }
                    } else if dropped(file, first + row, mask, excludes) {
                        flags[shard].push((m.c, m.len));
                    } else {
                        defs[shard].push((m.c, m.len, index as u32, row as u32, special));
                    }
                }
            }
            (defs, flags)
        })
        .collect();
    // Each shard's defined names in input order; a repeat flags its name.
    let mut shards: Vec<ShardNames> = (0..NSHARDS)
        .into_par_iter()
        .map(|shard| {
            let count: usize = groups.iter().map(|(defs, _)| defs[shard].len()).sum();
            let mut table = Shard::with_capacity_in(count, ArenaAlloc::new(storage));
            let mut first = Vec::with_capacity(count);
            let mut flagged = Vec::with_capacity(count);
            let mut locals = Vec::with_capacity(groups.len());
            for (defs, _) in &groups {
                let mut group_locals = Vec::with_capacity(defs[shard].len());
                for &(confirm, len, file, row, special) in &defs[shard] {
                    let local = match table.find(confirm, |entry| entry.matches(confirm, len as usize)) {
                        Some(entry) => {
                            flagged[entry.global_index() as usize] = true;
                            entry.global_index()
                        }
                        None => {
                            let local = first.len() as u32;
                            table.insert_unique(confirm, ShardEntry::new(confirm, len, local), |entry| {
                                entry.table_hash()
                            });
                            first.push((file, row));
                            flagged.push(special);
                            local
                        }
                    };
                    group_locals.push(local);
                }
                locals.push(group_locals);
            }
            for (_, flags) in &groups {
                for &(confirm, len) in &flags[shard] {
                    if let Some(entry) = table.find(confirm, |entry| entry.matches(confirm, len as usize)) {
                        flagged[entry.global_index() as usize] = true;
                    }
                }
            }
            ShardNames { table, first, flagged, locals }
        })
        .collect();
    drop(groups);
    let mut def_base = [0u32; NSHARDS];
    let mut defined = 0u32;
    for (shard, names) in shards.iter().enumerate() {
        def_base[shard] = defined;
        defined = defined.checked_add(names.first.len() as u32).expect("global-symbol count exceeds u32");
    }
    let facts = Facts {
        pairs: zeroed_atomics(2 * defined as usize),
        typed: if lld { Vec::new() } else { zeroed_atomics(defined as usize) },
        visibility: zeroed_bytes(defined as usize),
    };
    let mut slots: Vec<&'link mut [u32]> = files
        .par_iter()
        .map(|file| storage.with_arena(|arena| arena.slice_zeroed::<u32>(file.gsym_meta_all().len())))
        .collect();
    // Every row's global: a kept definition's from its group's list in
    // order, any other row's by one lookup. References to plain names fold
    // their facts; flagged names' rows and unresolved rows are listed.
    let per_group: Vec<GroupRows> = slots
        .par_chunks_mut(GROUP)
        .enumerate()
        .map(|(group, group_slots)| {
            let mut flagged = Vec::new();
            let mut unresolved = Vec::new();
            let mut cursor = [0usize; NSHARDS];
            for (offset, slots) in group_slots.iter_mut().enumerate() {
                let file_idx = group * GROUP + offset;
                let file = files[file_idx];
                let mask = discarded.get(file_idx).and_then(Option::as_deref);
                let excludes = excludes(file, relocatable, lld);
                let first = file.first_global.min(file.symbols.len());
                for (row, ((slot, m), symbol)) in
                    slots.iter_mut().zip(file.gsym_meta_all()).zip(&file.symbols[first..]).enumerate()
                {
                    let shard = shard_of(m.h);
                    let names = &shards[shard];
                    let undefined = symbol.is_undef();
                    let local = if !undefined && !dropped(file, first + row, mask, excludes) {
                        let local = names.locals[group][cursor[shard]];
                        cursor[shard] += 1;
                        local as usize
                    } else {
                        match names.table.find(m.c, |entry| entry.matches(m.c, m.len as usize)) {
                            Some(entry) => entry.global_index() as usize,
                            None => {
                                unresolved.push((file_idx as u32, row as u32, shard as u8));
                                continue;
                            }
                        }
                    };
                    let global = def_base[shard] + local as u32;
                    *slot = global;
                    if names.flagged[local] {
                        flagged.push(Occurrence { global, file: file_idx as u32, row: row as u32 });
                        continue;
                    }
                    if !undefined {
                        continue;
                    }
                    let at = position(file_idx, row);
                    let kind = u64::from(symbol.sym_type() & 15);
                    let index = global as usize;
                    if symbol.binding() != STB_WEAK {
                        keep_least(&facts.pairs[2 * index], at);
                    }
                    keep_least(&facts.pairs[2 * index + 1], (at << 4) | kind);
                    if !lld && symbol.sym_type() != STT_NOTYPE {
                        keep_least(&facts.typed[index], (at << 4) | kind);
                    }
                    let visibility = symbol.st_other & 3;
                    if visibility != 0 {
                        facts.visibility[index].fetch_max(strength(visibility), Ordering::Relaxed);
                    }
                }
            }
            (flagged, unresolved)
        })
        .collect();
    for names in &mut shards {
        names.locals = Vec::new();
    }
    // Undefined names, each shard's in first-occurrence order.
    let undefined_rows: Vec<Vec<(u32, u32, u32)>> = shards
        .par_iter_mut()
        .enumerate()
        .map(|(shard, names)| {
            let defined_here = names.first.len() as u32;
            let mut rows = Vec::new();
            let mut next = defined_here;
            for (_, unresolved) in &per_group {
                for &(file_idx, row, at) in unresolved {
                    if at as usize != shard {
                        continue;
                    }
                    let m = &files[file_idx as usize].gsym_meta_all()[row as usize];
                    let local = match names.table.find(m.c, |entry| entry.matches(m.c, m.len as usize)) {
                        Some(entry) => entry.global_index(),
                        None => {
                            names
                                .table
                                .insert_unique(m.c, ShardEntry::new(m.c, m.len, next), |entry| entry.table_hash());
                            next += 1;
                            next - 1
                        }
                    };
                    rows.push((file_idx, row, local - defined_here));
                }
            }
            rows
        })
        .collect();
    let mut undef_base = [0u32; NSHARDS];
    let mut total = defined;
    for (shard, names) in shards.iter().enumerate() {
        undef_base[shard] = total;
        let undefined_here = names.table.len() - names.first.len();
        total = total.checked_add(undefined_here as u32).expect("global-symbol count exceeds u32");
    }
    shards.par_iter_mut().enumerate().for_each(|(shard, names)| {
        let defined_here = names.first.len() as u32;
        for entry in names.table.iter_mut() {
            if entry.global_index() < defined_here {
                entry.rebase(def_base[shard]);
            } else {
                entry.rebase(undef_base[shard] - defined_here);
            }
        }
    });
    // Every flagged name's occurrences, in input order per name.
    let mut occurrences: Vec<Occurrence> = Vec::new();
    for (shard, rows) in undefined_rows.iter().enumerate() {
        for &(file, row, index) in rows {
            let global = undef_base[shard] + index;
            slots[file as usize][row as usize] = global;
            occurrences.push(Occurrence { global, file, row });
        }
    }
    for (flagged, _) in per_group {
        occurrences.extend(flagged);
    }
    occurrences.par_sort_unstable_by_key(|occurrence| (occurrence.global, occurrence.file, occurrence.row));
    Front { storage, shards, def_base, defined, total, facts, slots, occurrences, lld }
}

/// The rest of `resolve_mid`: flagged names' replay and every record.
pub fn finish<'link>(
    front: Front<'link>,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    let Front { storage, shards, def_base, defined, total, facts, slots, occurrences, lld } = front;
    let replayed: Vec<Replayed<'link>> = occurrences
        .par_chunk_by(|a, b| a.global == b.global)
        .map(|occurrences| replay::replay(files, discarded, &policy, occurrences))
        .collect();
    // Plain defined names from their definition and facts.
    let mut globals: Vec<Global<'link>> = Vec::with_capacity(total as usize + total as usize / 64 + 4096);
    let mut history: Vec<PositionalHistory> = Vec::new();
    {
        let spare = &mut globals.spare_capacity_mut()[..defined as usize];
        let mut regions = Vec::with_capacity(NSHARDS);
        let mut rest = spare;
        for names in &shards {
            let (region, tail) = std::mem::take(&mut rest).split_at_mut(names.first.len());
            regions.push(region);
            rest = tail;
        }
        let demands: Vec<Vec<PositionalHistory>> = regions
            .into_par_iter()
            .zip(shards.par_iter())
            .enumerate()
            .map(|(shard, (region, names))| {
                let mut demands = Vec::new();
                for (local, (slot, &(file_idx, row))) in region.iter_mut().zip(&names.first).enumerate() {
                    let global = def_base[shard] + local as u32;
                    let file = files[file_idx as usize];
                    let mut g = Global::undefined(row_name(file, row as usize));
                    if !names.flagged[local] {
                        plain(&mut g, files, file_idx as usize, row as usize, global, &facts, lld, &mut demands);
                    }
                    slot.write(g);
                }
                demands
            })
            .collect();
        history.extend(demands.into_iter().flatten());
    }
    // SAFETY: the shard regions partition [0, defined) and every slot was written.
    unsafe { globals.set_len(defined as usize) };
    let mut errors = Vec::new();
    let mut tls_candidates = Vec::new();
    let mut saw_common = false;
    let mut undefined_globals: Vec<Option<Global<'link>>> = (defined..total).map(|_| None).collect();
    for (replayed, chunk) in replayed.into_iter().zip(occurrences.chunk_by(|a, b| a.global == b.global)) {
        let global = chunk[0].global;
        errors.extend(replayed.errors);
        history.extend(replayed.history);
        saw_common |= replayed.saw_common;
        if replayed.tls_candidate {
            tls_candidates.push(GlobalId::from_u32(global));
        }
        if global < defined {
            globals[global as usize] = replayed.global;
        } else {
            undefined_globals[(global - defined) as usize] = Some(replayed.global);
        }
    }
    globals.extend(undefined_globals.into_iter().map(|global| global.expect("every undefined name occurs")));
    let undefined: Vec<GlobalId> = (globals.iter().enumerate())
        .filter(|(_, global)| global.rank() == bald_global_record::RANK_UNDEF)
        .map(|(index, _)| GlobalId::from_u32(index as u32))
        .collect();
    let mut shard_out: Vec<ShardOut<'link>> = shards
        .into_iter()
        .map(|names| ShardOut {
            map: names.table,
            errors: Vec::new(),
            saw_common: false,
            positional_history: Vec::new(),
            undefined: Vec::new(),
            tls_candidates: Vec::new(),
            marker: std::marker::PhantomData,
        })
        .collect();
    let out = &mut shard_out[0];
    out.errors = errors;
    out.saw_common = saw_common;
    out.positional_history = history;
    out.undefined = undefined;
    out.tls_candidates = tls_candidates;
    let file_globals = slots.into_iter().map(bytemuck::cast_slice_mut).collect();
    ResolveMid {
        name_hash_keys: storage.name_hash().keys(),
        globals: GlobalTable::from_records(globals),
        shard_out,
        file_globals,
        errors: Vec::new(),
        keyed: None,
    }
}

#[inline]
pub(crate) fn strength(visibility: u8) -> u8 {
    match visibility {
        1 => 3,
        2 => 2,
        3 => 1,
        _ => 0,
    }
}

#[inline]
fn visibility_of(strength: u8) -> u8 {
    match strength {
        3 => 1,
        2 => 2,
        1 => 3,
        _ => 0,
    }
}

/// A plain name's global: its one definition, and its references' facts as
/// the walk would have folded them in input order.
#[allow(clippy::too_many_arguments)]
#[inline]
fn plain(
    g: &mut Global<'_>,
    files: &[FileRef<'_>],
    file_idx: usize,
    row: usize,
    global: u32,
    facts: &Facts,
    lld: bool,
    demands: &mut Vec<PositionalHistory>,
) {
    let file = files[file_idx];
    let symbol_idx = file.first_global + row;
    let symbol = &file.symbols[symbol_idx];
    let index = global as usize;
    g.set_def(Definition::Section(InputSymbolId::from_usize_unchecked(file_idx, symbol_idx)));
    g.set_rank(if symbol.binding() == STB_WEAK { RANK_WEAK } else { RANK_STRONG });
    g.set_visibility(symbol.st_other & 3);
    let Some(first) = least(&facts.pairs[2 * index + 1]) else {
        return;
    };
    let strong = least(&facts.pairs[2 * index]);
    if let Some(at) = strong {
        let first = FileId::from_u32((at >> ROW_BITS) as u32);
        if at < position(file_idx, row) {
            demands.push(PositionalHistory::Demand { global: GlobalId::from_u32(global), file: first });
        }
        g.set_strong_ref(Some(StrongReference::File(first)));
    }
    let visibility = strength(symbol.st_other & 3).max(facts.visibility[index].load(Ordering::Relaxed));
    g.set_visibility(visibility_of(visibility));
    g.set_tls(g.tls() | TLS_PLAIN_REFERENCE);
    let typed = if lld { Some(first) } else { least(&facts.typed[index]) };
    if let Some(typed) = typed {
        g.set_unresolved_type((typed & 15) as u8);
    }
}

/// What resolution's first phase produced: today's occurrence lists, or
/// nothing, when the symbol db resolves (after COMDAT selection, in the
/// resolution arm: beside GC's precompute it only contends for memory).
pub enum Early<'link> {
    Phase1(Box<bald_resolve_shards::Phase1<'link>>),
    Db,
}

/// COMDAT selection (`dedup`) and, unless `db`, today's phase 1 beside it.
pub fn early<'link, D: Send>(
    serial: bool,
    db: bool,
    dedup: impl FnOnce() -> anyhow::Result<D> + Send,
    phase1: impl FnOnce() -> anyhow::Result<bald_resolve_shards::Phase1<'link>> + Send,
) -> (anyhow::Result<D>, anyhow::Result<Early<'link>>) {
    if db {
        return (dedup(), Ok(Early::Db));
    }
    let (selected, phase1) = bald_join::join(serial, dedup, phase1);
    (selected, phase1.map(|phase1| Early::Phase1(Box::new(phase1))))
}

/// Phases 1-2 of resolution from `early`; with `BALD_INTERNAL_DB_MID=verify`,
/// today's way checked against the symbol db's (without `--wrap`).
pub fn resolve<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    early: Early<'link>,
    policy: ResolvePolicy<'_>,
    wrap_empty: bool,
) -> ResolveMid<'link> {
    let phase1 = match early {
        Early::Db => return resolve_mid(storage, files, discarded, policy),
        Early::Phase1(phase1) => *phase1,
    };
    let old = bald_resolve_shards::resolve_mid(storage, files, discarded, phase1, policy);
    if wrap_empty && bald_env::db_mid() == Some(true) {
        let new = resolve_mid(storage, files, discarded, policy);
        let lines = compare::differences(files, &old, &new, 20);
        assert!(lines.is_empty(), "symbol db resolution differs:\n{}", lines.join("\n"));
    }
    old
}

/// Whether to resolve through the symbol db alone: asked for, without
/// `--wrap` (whose renames only phase 1 applies) and without `/DISCARD/`
/// edits to the COMDAT masks.
pub fn db_path(wrap_empty: bool, discard_sections_empty: bool) -> bool {
    wrap_empty && discard_sections_empty && bald_env::db_mid() == Some(false)
}
