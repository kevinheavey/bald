//! Resolution without an ordered walk for most names.
//!
//! The ordered walk visits every global occurrence of every loaded file, by
//! name shard, in (file, symbol) order. For a name with at most one plain
//! definition (no COMMON, GNU_UNIQUE, TLS, or COMDAT-discarded or excluded
//! copy), everything the walk decides is a commutative aggregate of its
//! occurrences: the earliest occurrence, the earliest (typed, strong)
//! reference, the definition, the strongest visibility. One file-parallel
//! pass gathers those per name id, then each name's global is built from
//! them, in the shard order the walk would create it. Every other name
//! ("complex") keeps the walk: [`Plan::per_file`] lists only its
//! occurrences, and its global is pre-created where the walk would make it.
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, InputSymbolId};
use bald_resolve_name_table::NameTable;
use bald_resolve_shard_state::{ShardGlobalId, ShardedGlobalId, UnrebasedPositionalHistory};
use bald_resolve_types::{
    Definition, FileOccurrences, Global, NSHARDS, Occ, RANK_STRONG, RANK_WEAK, TLS_PLAIN_REFERENCE, shard_of_hash,
};
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// Rows ahead whose name state is fetched.
const AHEAD: usize = 16;
const ANY_UNDEF: u32 = 1;
const DEFINED: u32 = 2;
const COMPLEX: u32 = 4;
const VARIANT_CC: u32 = 8;
/// Bits `VISIBILITY << strength` for each visibility strength 1..=3.
const VISIBILITY: u32 = 8;
/// The one plain definition is weak.
const WEAK_DEF: u32 = 128;

/// Per name: the earliest occurrence of each kind as `u32::MAX - ordinal`
/// (so zero, the arena's initial value, means none and `fetch_max` keeps
/// the earliest), flags, and the name's shard-local global. `typed` is the
/// earliest reference whose type the global keeps: LLD keeps the first
/// declaration's, GNU the first non-NOTYPE one.
#[repr(C, align(32))]
struct State {
    first: AtomicU32,
    strong: AtomicU32,
    def: AtomicU32,
    typed: AtomicU32,
    flags: AtomicU32,
    local: AtomicU32,
}

#[inline(always)]
fn note(cell: &AtomicU32, ordinal: u32) {
    let value = u32::MAX - ordinal;
    if cell.load(Relaxed) < value {
        cell.fetch_max(value, Relaxed);
    }
}

#[inline(always)]
fn earliest(cell: &AtomicU32) -> Option<u32> {
    let value = cell.load(Relaxed);
    (value != 0).then(|| u32::MAX - value)
}

/// `merge_visibility`'s order: internal over hidden over protected.
fn strength(visibility: u8) -> u32 {
    match visibility {
        1 => 3,
        2 => 2,
        3 => 1,
        _ => 0,
    }
}

fn visibility_of(flags: u32) -> u8 {
    if flags & (VISIBILITY << 3) != 0 {
        1
    } else if flags & (VISIBILITY << 2) != 0 {
        2
    } else if flags & (VISIBILITY << 1) != 0 {
        3
    } else {
        0
    }
}

/// What the walk still has to do, and what it starts from.
pub struct Plan<'link> {
    /// Per shard, every global in walk-creation order: simple names
    /// resolved, complex ones as the walk would first create them.
    pub globals: Vec<Vec<Global<'link>>>,
    /// Per shard, simple names' positional history with each entry's row
    /// ordinal, ascending.
    pub history: Vec<Vec<(u32, UnrebasedPositionalHistory)>>,
    /// The complex names' occurrences, in phase 1's per-file layout.
    pub per_file: Vec<FileOccurrences<'link>>,
    /// Each file's first row ordinal.
    pub file_base: Vec<u32>,
}

pub struct Inputs<'a, 'link> {
    pub storage: &'link LinkStorage,
    pub files: &'a [FileRef<'link>],
    pub discarded: &'a [Option<Vec<bool>>],
    pub names: &'a NameTable,
    /// Each file's row ids.
    pub rows: &'a [&'a [u32]],
    /// Per name id, its shard-local global plus one (written here).
    pub remap: &'a [AtomicU32],
    pub lld: bool,
    /// Whether SHF_EXCLUDE sections drop definitions (`EXCLUDE` of the walk).
    pub exclude: bool,
}

/// Disjoint writes into each shard's globals from the row pass.
#[derive(Clone, Copy)]
struct Shared<'link>(*mut Global<'link>);
// SAFETY: every write through it targets a field only one row writes.
unsafe impl Send for Shared<'_> {}
// SAFETY: as above.
unsafe impl Sync for Shared<'_> {}

/// Resolve every simple name and lay out the walk for the others. Fills
/// `file_globals` for every row.
pub fn plan<'link>(inputs: Inputs<'_, 'link>, file_globals: &mut [&'link mut [ShardedGlobalId]]) -> Plan<'link> {
    let Inputs { storage, files, discarded, names, rows, remap, lld, exclude } = inputs;
    let mut file_base = Vec::with_capacity(files.len() + 1);
    let mut total = 0u32;
    for file_rows in rows {
        file_base.push(total);
        total = total.checked_add(file_rows.len() as u32).expect("global rows exceed u32");
    }
    file_base.push(total);
    let states: &[State] = {
        let cells = storage.with_arena(|arena| arena.slice_zeroed::<[u64; 4]>(names.id_bound() + 1));
        // Fault every page in by a write: a read first would map the shared
        // zero page, and the first update would then copy it and flush every
        // CPU's TLB.
        cells.par_chunks_mut(128).for_each(|chunk| {
            // SAFETY: an in-bounds write of the zero the cell already holds.
            unsafe { std::ptr::write_volatile(chunk.as_mut_ptr().cast::<u64>(), 0) };
        });
        let skip = cells.as_ptr().align_offset(std::mem::align_of::<State>());
        assert!(skip < 4, "an arena slice is at least 8-byte aligned");
        // SAFETY: State is a 32-byte, 32-aligned record of atomics; `skip`
        // u64 cells (under one record) align the start, the extra record
        // covers them, and zero is a valid value of every field.
        unsafe { std::slice::from_raw_parts(cells.as_ptr().cast::<u64>().add(skip).cast::<State>(), names.id_bound()) }
    };
    files.par_iter().enumerate().for_each(|(file_idx, obj)| {
        gather(obj, file_base[file_idx], rows[file_idx], discarded[file_idx].as_deref(), states, lld, exclude)
    });
    // Number each shard's names by first occurrence, the walk's order:
    // sort each name-table shard's names, then merge the four that make up
    // a resolution shard. Start every global as the walk does.
    let sorted: Vec<Vec<u64>> = (0..bald_resolve_name_table::SHARDS)
        .into_par_iter()
        .map(|table_shard| {
            let ids = names.shard_ids(table_shard);
            let mut order: Vec<u64> = Vec::with_capacity((ids.end - ids.start) as usize);
            for id in ids {
                if let Some(first) = earliest(&states[id as usize].first) {
                    order.push((u64::from(first) << 32) | u64::from(id));
                }
            }
            order.sort_unstable();
            order
        })
        .collect();
    let mut globals: Vec<Vec<Global<'link>>> = (0..NSHARDS)
        .into_par_iter()
        .map(|shard| {
            let parts: Vec<&[u64]> =
                (shard..bald_resolve_name_table::SHARDS).step_by(NSHARDS).map(|part| sorted[part].as_slice()).collect();
            let mut cursors = vec![0usize; parts.len()];
            let total: usize = parts.iter().map(|part| part.len()).sum();
            for local in 0..total {
                let (part, _) = parts
                    .iter()
                    .enumerate()
                    .filter(|&(part, keys)| cursors[part] < keys.len())
                    .min_by_key(|&(part, keys)| keys[cursors[part]])
                    .expect("a merge step has a remaining key");
                let id = parts[part][cursors[part]] as u32 as usize;
                cursors[part] += 1;
                states[id].local.store(local as u32, Relaxed);
                remap[id].store(local as u32 + 1, Relaxed);
            }
            vec![Global::undefined(b""); total]
        })
        .collect();
    let shared: Vec<Shared<'link>> = globals.iter_mut().map(|shard| Shared(shard.as_mut_ptr())).collect();
    let visited: Vec<(FileOccurrences<'link>, Vec<(u32, u32, UnrebasedPositionalHistory)>)> = files
        .par_iter()
        .zip(file_globals.par_iter_mut())
        .enumerate()
        .map(|(file_idx, (obj, slots))| {
            let rows = Rows { file_idx, base: file_base[file_idx], rows: rows[file_idx], states, shared: &shared };
            visit_rows(storage, obj, rows, slots)
        })
        .collect();
    let history: Vec<Vec<(u32, UnrebasedPositionalHistory)>> = (0..NSHARDS)
        .into_par_iter()
        .map(|shard| {
            let mut entries: Vec<(u32, UnrebasedPositionalHistory)> = visited
                .iter()
                .flat_map(|(_, entries)| entries.iter())
                .filter(|&&(of, _, _)| of as usize == shard)
                .map(|&(_, ordinal, entry)| (ordinal, entry))
                .collect();
            entries.sort_unstable_by_key(|&(ordinal, _)| ordinal);
            entries
        })
        .collect();
    let per_file = visited.into_iter().map(|(occurrences, _)| occurrences).collect();
    Plan { globals, history, per_file, file_base }
}

#[inline]
fn gather(
    obj: &FileRef<'_>,
    base: u32,
    rows: &[u32],
    mask: Option<&[bool]>,
    states: &[State],
    lld: bool,
    exclude: bool,
) {
    let fg = obj.first_global;
    let excludes = exclude && obj.section_features.has_excluded(lld);
    let variant = matches!(obj.e_machine, bald_elf_types::EM_AARCH64 | bald_elf_types::EM_RISCV);
    for (row, &id) in rows.iter().enumerate() {
        if let Some(&ahead) = rows.get(row + AHEAD) {
            bald_parallel_write::prefetch_read(&states[ahead as usize]);
        }
        let sym_idx = fg + row;
        let sym = &obj.symbols[sym_idx];
        let ordinal = base + row as u32;
        let state = &states[id as usize];
        note(&state.first, ordinal);
        let mut flags = 0;
        if variant && sym.st_other & 0x80 != 0 {
            flags |= VARIANT_CC;
        }
        let visibility = strength(sym.st_other & 3);
        if visibility != 0 {
            flags |= VISIBILITY << visibility;
        }
        if sym.sym_type() == bald_elf_types::STT_TLS {
            flags |= COMPLEX;
        }
        if sym.is_undef() {
            flags |= ANY_UNDEF;
            if lld || sym.sym_type() != bald_elf_types::STT_NOTYPE {
                note(&state.typed, ordinal);
            }
            if sym.binding() != bald_elf_types::STB_WEAK {
                note(&state.strong, ordinal);
            }
        } else if sym.is_common() {
            flags |= COMPLEX;
        } else {
            let section = obj.sym_real_section(sym_idx);
            let excluded = excludes
                && section
                    .is_some_and(|section| obj.sections[section.index()].sh_flags & bald_elf_types::SHF_EXCLUDE != 0);
            let lost = excluded || mask.is_some_and(|mask| section.is_some_and(|section| mask[section.index()]));
            if lost || (lld && sym.binding() == bald_elf_types::STB_GNU_UNIQUE) {
                flags |= COMPLEX;
            } else {
                note(&state.def, ordinal);
                if sym.binding() == bald_elf_types::STB_WEAK {
                    flags |= WEAK_DEF;
                }
                if state.flags.fetch_or(DEFINED, Relaxed) & DEFINED != 0 {
                    flags |= COMPLEX;
                }
            }
        }
        if flags != 0 && state.flags.load(Relaxed) & flags != flags {
            state.flags.fetch_or(flags, Relaxed);
        }
    }
}

struct Rows<'a, 'link> {
    file_idx: usize,
    base: u32,
    rows: &'a [u32],
    states: &'a [State],
    shared: &'a [Shared<'link>],
}

/// Write every row's sharded global and, from the earliest rows of each
/// kind, the fields of their names' globals that come from them (each field
/// has one such row). Collect the complex names' occurrences of `obj` by
/// shard, in symbol order, and the positional history the walk would record.
#[allow(clippy::type_complexity)]
fn visit_rows<'link>(
    storage: &'link LinkStorage,
    obj: &FileRef<'link>,
    rows: Rows<'_, 'link>,
    slots: &mut [ShardedGlobalId],
) -> (FileOccurrences<'link>, Vec<(u32, u32, UnrebasedPositionalHistory)>) {
    let Rows { file_idx, base, rows, states, shared } = rows;
    let fg = obj.first_global;
    let file = FileId::from_usize_unchecked(file_idx);
    let mut counts = [0u32; NSHARDS];
    let mut complex = 0usize;
    let mut history = Vec::new();
    for ((row, &id), slot) in rows.iter().enumerate().zip(slots.iter_mut()) {
        if let Some(&ahead) = rows.get(row + AHEAD) {
            bald_parallel_write::prefetch_read(&states[ahead as usize]);
        }
        let meta = &obj.gsym_meta[row];
        let shard = shard_of_hash(meta.h);
        let state = &states[id as usize];
        let local = state.local.load(Relaxed);
        *slot = ShardedGlobalId::new(shard, ShardGlobalId::from_u32(local));
        let ordinal = base + row as u32;
        let mark = u32::MAX - ordinal;
        let flags = state.flags.load(Relaxed);
        let sym = &obj.symbols[fg + row];
        // SAFETY: `local` indexes its shard's globals, sized by numbering.
        let global = unsafe { shared[shard].0.add(local as usize) };
        if state.first.load(Relaxed) == mark {
            let start = sym.st_name as usize;
            let name = obj.strtab.get(start..start + meta.len as usize).unwrap_or(&[]);
            // SAFETY: only a name's first row writes its name and these
            // flag fields, and nothing reads the globals until all rows join.
            unsafe {
                Global::write_name(global, name);
                if flags & COMPLEX == 0 {
                    std::ptr::addr_of_mut!((*global).visibility).write(visibility_of(flags));
                    std::ptr::addr_of_mut!((*global).variant_cc).write(flags & VARIANT_CC != 0);
                    if flags & ANY_UNDEF != 0 {
                        std::ptr::addr_of_mut!((*global).tls).write(TLS_PLAIN_REFERENCE);
                    }
                }
            }
        }
        if flags & COMPLEX != 0 {
            counts[shard] += 1;
            complex += 1;
            continue;
        }
        // SAFETY (all three): each field below has exactly one writing row,
        // the earliest of its kind.
        if state.def.load(Relaxed) == mark {
            let def = Definition::Section(InputSymbolId::from_usize_unchecked(file_idx, fg + row));
            let rank = if flags & WEAK_DEF != 0 { RANK_WEAK } else { RANK_STRONG };
            unsafe {
                std::ptr::addr_of_mut!((*global).def).write(def);
                std::ptr::addr_of_mut!((*global).rank).write(rank);
            }
        }
        if state.strong.load(Relaxed) == mark {
            unsafe { Global::write_strong_ref(global, file) };
            // The walk displaces the undefined global when the definition
            // arrives: a strong reference before it is a demand.
            if let Some(def) = earliest(&state.def).filter(|&def| def > ordinal) {
                let global = ShardGlobalId::from_u32(local);
                history.push((shard as u32, def, UnrebasedPositionalHistory::Demand { global, file }));
            }
        }
        if state.typed.load(Relaxed) == mark {
            unsafe { std::ptr::addr_of_mut!((*global).undef_type).write(sym.sym_type() & 15) };
        }
    }
    if complex == 0 {
        return ((&[], &bald_input_types::COMDAT_OFFSETS_ZERO), history);
    }
    let mut offsets = [0u32; NSHARDS + 1];
    for shard in 0..NSHARDS {
        offsets[shard + 1] = offsets[shard] + counts[shard];
    }
    let occurrences = storage.with_arena(|arena| {
        let mut cursor = offsets;
        let sorted = arena.slice(complex, Occ::original(0, 0, 0));
        for (row, &id) in rows.iter().enumerate() {
            if states[id as usize].flags.load(Relaxed) & COMPLEX != 0 {
                let meta = &obj.gsym_meta[row];
                let shard = shard_of_hash(meta.h);
                sorted[cursor[shard] as usize] = Occ::original((fg + row) as u32, meta.len, meta.c);
                cursor[shard] += 1;
            }
        }
        // SAFETY: metadata teardown drops owned containers without reading borrowed input.
        (&*sorted, &*unsafe { arena.boxed_borrowed(offsets) })
    });
    (occurrences, history)
}
