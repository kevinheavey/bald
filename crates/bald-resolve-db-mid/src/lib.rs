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

/// A global row routed to its name's shard: name identity, kind, input
/// position. 20 bytes, so a shard's rows stream.
#[derive(Clone, Copy)]
struct Routed {
    confirm: [u32; 2],
    /// Name length, kind in the top bits.
    len_kind: u32,
    file: u32,
    row: u32,
}

const KIND_SHIFT: u32 = 29;
// Row kinds: kept definitions and references, each `+ 1` when special
// (COMMON, TLS, UNIQUE, variant CC: the name replays), and definitions
// discarded with COMDAT or `SHF_EXCLUDE` (references that make it replay).
const DEF: u32 = 0;
const DEF_SPECIAL: u32 = 1;
const REF: u32 = 2;
const REF_SPECIAL: u32 = 3;
const DROPPED: u32 = 4;

impl Routed {
    #[inline]
    fn new(confirm: u64, len: u32, kind: u32, file: usize, row: usize) -> Self {
        debug_assert!(len < 1 << KIND_SHIFT);
        Self {
            confirm: [confirm as u32, (confirm >> 32) as u32],
            len_kind: len | kind << KIND_SHIFT,
            file: file as u32,
            row: row as u32,
        }
    }
    #[inline]
    fn confirm(self) -> u64 {
        u64::from(self.confirm[0]) | u64::from(self.confirm[1]) << 32
    }
    #[inline]
    fn len(self) -> usize {
        (self.len_kind & ((1 << KIND_SHIFT) - 1)) as usize
    }
    #[inline]
    fn kind(self) -> u32 {
        self.len_kind >> KIND_SHIFT
    }
}

/// The order-free facts a plain name's references contribute, folded in
/// input order by the name's shard.
#[derive(Clone, Copy)]
pub(crate) struct Fact {
    /// The first strong reference's position, or `NO_POSITION`.
    strong: u64,
    /// The first reference's `(position << 4) | type`, or `NO_POSITION`.
    first: u64,
    /// GNU: the first typed reference's `(position << 4) | type`.
    typed: u64,
    /// The strictest reference visibility, as `strength`.
    visibility: u8,
}

const NO_POSITION: u64 = u64::MAX;

const NO_FACT: Fact = Fact { strong: NO_POSITION, first: NO_POSITION, typed: NO_POSITION, visibility: 0 };
struct ShardNames {
    table: Shard,
    /// Per defined name (local index): its first definition (file, row).
    first: Vec<(u32, u32)>,
    /// Per defined name: whether it replays.
    flagged: Vec<bool>,
    /// Per defined name: its references' facts (plain names only).
    facts: Vec<Fact>,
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
    total: u32,
    slots: Vec<&'link mut [u32]>,
    occurrences: Vec<Occurrence>,
    lld: bool,
}

/// Per-file slot arrays, written by every shard at its own rows.
struct Slots(Vec<*mut u32>);
// SAFETY: shards write disjoint rows (each row's name has one shard).
unsafe impl Sync for Slots {}
impl Slots {
    /// # Safety
    /// `row` is in bounds and no other thread writes it.
    #[inline]
    unsafe fn write(&self, file: u32, row: u32, global: u32) {
        // SAFETY: per the caller.
        unsafe { self.0[file as usize].add(row as usize).write(global) };
    }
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
    // Every global row, routed to its name's shard, per group of inputs, in
    // input order.
    let groups: Vec<Vec<Vec<Routed>>> = (0..files.len().div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let files_here = &files[group * GROUP..((group + 1) * GROUP).min(files.len())];
            let mut counts = [0usize; NSHARDS];
            for file in files_here {
                for m in file.gsym_meta_all() {
                    counts[shard_of(m.h)] += 1;
                }
            }
            let mut lists: Vec<Vec<Routed>> = counts.iter().map(|&count| Vec::with_capacity(count)).collect();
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
                    let kind = match (symbol.is_undef(), special) {
                        (true, special) => REF + u32::from(special),
                        _ if dropped(file, first + row, mask, excludes) => DROPPED,
                        (false, special) => DEF + u32::from(special),
                    };
                    lists[shard_of(m.h)].push(Routed::new(m.c, m.len, kind, index, row));
                }
            }
            lists
        })
        .collect();
    // Each shard's defined names in input order; a repeat, a discarded copy
    // or a special reference flags its name.
    let mut shards: Vec<(ShardNames, u32)> = (0..NSHARDS)
        .into_par_iter()
        .map(|shard| {
            let count: usize = groups.iter().map(|lists| lists[shard].len()).sum();
            let mut table = Shard::with_capacity_in(count / 2, ArenaAlloc::new(storage));
            let mut first = Vec::new();
            let mut flagged = Vec::new();
            let mut late_flags = 0u32;
            for lists in &groups {
                for routed in &lists[shard] {
                    let (confirm, len) = (routed.confirm(), routed.len());
                    match routed.kind() {
                        kind @ (DEF | DEF_SPECIAL) => match table.find(confirm, |entry| entry.matches(confirm, len)) {
                            Some(entry) => flagged[entry.global_index() as usize] = true,
                            None => {
                                let local = first.len() as u32;
                                table.insert_unique(confirm, ShardEntry::new(confirm, len as u32, local), |entry| {
                                    entry.table_hash()
                                });
                                first.push((routed.file, routed.row));
                                flagged.push(kind == DEF_SPECIAL);
                            }
                        },
                        REF => {}
                        _ => late_flags += 1,
                    }
                }
            }
            if late_flags != 0 {
                for lists in &groups {
                    for routed in &lists[shard] {
                        if matches!(routed.kind(), REF_SPECIAL | DROPPED) {
                            let (confirm, len) = (routed.confirm(), routed.len());
                            if let Some(entry) = table.find(confirm, |entry| entry.matches(confirm, len)) {
                                flagged[entry.global_index() as usize] = true;
                            }
                        }
                    }
                }
            }
            let facts = vec![NO_FACT; first.len()];
            (ShardNames { table, first, flagged, facts }, 0)
        })
        .collect();
    let mut def_base = [0u32; NSHARDS];
    let mut defined = 0u32;
    for (shard, (names, _)) in shards.iter().enumerate() {
        def_base[shard] = defined;
        defined = defined.checked_add(names.first.len() as u32).expect("global-symbol count exceeds u32");
    }
    let mut slots: Vec<&'link mut [u32]> = files
        .par_iter()
        .map(|file| storage.with_arena(|arena| arena.slice_zeroed::<u32>(file.gsym_meta_all().len())))
        .collect();
    let slot_table = Slots(slots.iter_mut().map(|slots| slots.as_mut_ptr()).collect());
    let slot_table = &slot_table;
    // Every row's name, in each shard's input order: defined names' rows get
    // their global; plain names fold their references' facts; flagged
    // names' rows are listed; a name nothing defines is numbered after the
    // shard's defined names, in first-occurrence order.
    let lists: Vec<(Vec<Occurrence>, Vec<Occurrence>)> = shards
        .par_iter_mut()
        .enumerate()
        .map(|(shard, (names, undefined_here))| {
            let defined_here = names.first.len() as u32;
            let mut flagged = Vec::new();
            let mut undefined = Vec::new();
            let mut next = defined_here;
            for lists in &groups {
                for routed in &lists[shard] {
                    let (confirm, len) = (routed.confirm(), routed.len());
                    let local = match names.table.find(confirm, |entry| entry.matches(confirm, len)) {
                        Some(entry) => entry.global_index(),
                        None => {
                            names.table.insert_unique(confirm, ShardEntry::new(confirm, len as u32, next), |entry| {
                                entry.table_hash()
                            });
                            next += 1;
                            next - 1
                        }
                    };
                    if local >= defined_here {
                        // Numbered later; the replay lists it.
                        undefined.push(Occurrence { global: local - defined_here, file: routed.file, row: routed.row });
                        continue;
                    }
                    let global = def_base[shard] + local;
                    // SAFETY: this row's name is this shard's alone.
                    unsafe { slot_table.write(routed.file, routed.row, global) };
                    if names.flagged[local as usize] {
                        flagged.push(Occurrence { global, file: routed.file, row: routed.row });
                        continue;
                    }
                    if routed.kind() != REF {
                        continue;
                    }
                    let symbol = &files[routed.file as usize].symbols
                        [files[routed.file as usize].first_global + routed.row as usize];
                    let fact = &mut names.facts[local as usize];
                    let at = position(routed.file as usize, routed.row as usize);
                    let kind = u64::from(symbol.sym_type() & 15);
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
                        fact.visibility = fact.visibility.max(strength(visibility));
                    }
                }
            }
            *undefined_here = next - defined_here;
            (flagged, undefined)
        })
        .collect();
    drop(groups);
    let mut undef_base = [0u32; NSHARDS];
    let mut total = defined;
    for (shard, (_, undefined_here)) in shards.iter().enumerate() {
        undef_base[shard] = total;
        total = total.checked_add(*undefined_here).expect("global-symbol count exceeds u32");
    }
    shards.par_iter_mut().enumerate().for_each(|(shard, (names, _))| {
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
    for (shard, (flagged, undefined)) in lists.into_iter().enumerate() {
        for mut occurrence in undefined {
            occurrence.global += undef_base[shard];
            slots[occurrence.file as usize][occurrence.row as usize] = occurrence.global;
            occurrences.push(occurrence);
        }
        occurrences.extend(flagged);
    }
    occurrences.par_sort_unstable_by_key(|occurrence| (occurrence.global, occurrence.file, occurrence.row));
    let shards = shards.into_iter().map(|(names, _)| names).collect();
    Front { storage, shards, def_base, total, slots, occurrences, lld }
}

/// The rest of `resolve_mid`: flagged names' replay and every record.
pub fn finish<'link>(
    front: Front<'link>,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    policy: ResolvePolicy<'_>,
) -> ResolveMid<'link> {
    let Front { storage, shards, def_base, total, slots, occurrences, lld } = front;
    // Every record is written once in place: defined names by shard, from
    // their definition and facts (a placeholder for flagged ones), then
    // every flagged name's replay over its own occurrences.
    let mut globals = GlobalTable::with_capacity(total as usize + total as usize / 64 + 4096);
    let spare = globals.spare(total as usize);
    let spare = &spare;
    let mut history: Vec<PositionalHistory> = shards
        .par_iter()
        .enumerate()
        .map(|(shard, names)| {
            let mut demands = Vec::new();
            for (local, &(file_idx, row)) in names.first.iter().enumerate() {
                let global = def_base[shard] + local as u32;
                let file = files[file_idx as usize];
                let mut g = Global::undefined(row_name(file, row as usize));
                if !names.flagged[local] {
                    plain(
                        &mut g,
                        files,
                        file_idx as usize,
                        row as usize,
                        global,
                        &names.facts[local],
                        lld,
                        &mut demands,
                    );
                }
                // SAFETY: in the room, and this shard's alone.
                unsafe { spare.write(global as usize, g) };
            }
            demands
        })
        .flatten()
        .collect();
    let replayed: Vec<(u32, bool, Replayed<'link>)> = occurrences
        .par_chunk_by(|a, b| a.global == b.global)
        .map(|occurrences| {
            let global = occurrences[0].global;
            let mut replayed = replay::replay(files, discarded, &policy, occurrences);
            // SAFETY: in the room; each name's chunk is its own, and the
            // defined pass above is done.
            unsafe { spare.write(global as usize, replayed.global) };
            let undefined = replayed.global.rank() == bald_global_record::RANK_UNDEF;
            replayed.global = Global::undefined(b"");
            (global, undefined, replayed)
        })
        .filter(|(_, undefined, replayed)| {
            *undefined
                || !replayed.errors.is_empty()
                || !replayed.history.is_empty()
                || replayed.tls_candidate
                || replayed.saw_common
        })
        .collect();
    let mut errors = Vec::new();
    let mut tls_candidates = Vec::new();
    let mut saw_common = false;
    // Only a replayed name can be undefined (a plain one has its definition);
    // the replay visits names in ascending order.
    let mut undefined: Vec<GlobalId> = Vec::new();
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
    // Undefined names: every one occurs, so the room is all written.
    // SAFETY: every slot below `total` was written above.
    unsafe { globals.assume_written(total as usize) };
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
        globals,
        shard_out,
        file_globals,
        errors: Vec::new(),
        keyed: None,
        def_sections: Vec::new(), // not recorded: GC reads each symbol's section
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
    fact: &Fact,
    lld: bool,
    demands: &mut Vec<PositionalHistory>,
) {
    let file = files[file_idx];
    let symbol_idx = file.first_global + row;
    let symbol = &file.symbols[symbol_idx];
    g.set_def(Definition::Section(InputSymbolId::from_usize_unchecked(file_idx, symbol_idx)));
    g.set_rank(if symbol.binding() == STB_WEAK { RANK_WEAK } else { RANK_STRONG });
    g.set_visibility(symbol.st_other & 3);
    if fact.first == NO_POSITION {
        return;
    }
    let first = fact.first;
    let strong = (fact.strong != NO_POSITION).then_some(fact.strong);
    if let Some(at) = strong {
        let first = FileId::from_u32((at >> ROW_BITS) as u32);
        if at < position(file_idx, row) {
            demands.push(PositionalHistory::Demand { global: GlobalId::from_u32(global), file: first });
        }
        g.set_strong_ref(Some(StrongReference::File(first)));
    }
    let visibility = strength(symbol.st_other & 3).max(fact.visibility);
    g.set_visibility(visibility_of(visibility));
    g.set_tls(g.tls() | TLS_PLAIN_REFERENCE);
    let typed = if lld { Some(first) } else { (fact.typed != NO_POSITION).then_some(fact.typed) };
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
