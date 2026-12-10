//! Resolution's middle stage (`ResolveMid`) built from the rows directly, in
//! Wild's model, for links whose every name is plain: one definition, and
//! references whose facts merge order-free (no TLS, variant calling
//! convention, UNIQUE, COMMON, dropped definition or unnamed row). Names are
//! numbered in definition order; the shard tables later stages look names up
//! in get one insert per name. `None` sends the link to the shard walk.
//!
//! Two passes over the rows: the first checks them and lists definitions by
//! shard; the second writes each row's global, each definition's record and,
//! for references, the facts they give their name in side arrays. A last
//! pass over names applies those facts where a name was referenced.
use bald_elf_types::{EM_AARCH64, EM_RISCV, STB_GNU_UNIQUE, STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId};
use bald_resolve_shard_state::ShardOut;
use bald_resolve_shards::ResolveMid;
use bald_resolve_types::{
    Definition, Global, NSHARDS, PositionalHistory, RANK_STRONG, RANK_WEAK, Shard, ShardEntry, StrongReference,
    TLS_PLAIN_REFERENCE, merge_visibility, shard_of_hash,
};
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

const GROUP: usize = 64;
/// Rows per task of the second pass.
const CHUNK: usize = 4096;
/// A reference's facts in its key's low byte: type, weak binding, visibility.
const WEAK: u64 = 1 << 4;

/// A group's chunks' definition counts, and its definitions by shard:
/// (confirm, length, chunk, index in chunk).
type GroupDefinitions = (Vec<u32>, Vec<Vec<(u64, u32, u32, u32)>>);

/// Each file's chunks: (file, first row, rows).
fn chunks(files: &[FileRef<'_>]) -> Vec<(u32, u32, u32)> {
    let mut out = Vec::new();
    for (index, file) in files.iter().enumerate() {
        let rows = file.gsym_meta_all().len();
        for start in (0..rows.max(1)).step_by(CHUNK) {
            out.push((index as u32, start as u32, (rows - start.min(rows)).min(CHUNK) as u32));
        }
    }
    out
}

pub fn produce<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    policy: crate::Policy,
    def_sections: bool,
) -> Option<ResolveMid<'link>> {
    let lld = policy.lld_duplicates;
    if files.len() >= 1 << 24 {
        return None;
    }
    let tasks = chunks(files);
    let refused = AtomicBool::new(false);
    // Pass 1: every row plain; each chunk's definitions, by shard.
    let groups: Vec<GroupDefinitions> = (0..tasks.len().div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let mut lists: Vec<Vec<(u64, u32, u32, u32)>> = (0..NSHARDS).map(|_| Vec::new()).collect();
            let mut counts = Vec::with_capacity(GROUP);
            let first_task = group * GROUP;
            for (task, &(index, start, rows)) in tasks.iter().enumerate().skip(first_task).take(GROUP) {
                let (index, start) = (index as usize, start as usize);
                let file = files[index];
                let mask = discarded.get(index).and_then(Option::as_deref);
                let excludes = !policy.relocatable && file.section_features.has_excluded(lld);
                let variant = matches!(file.e_machine, EM_AARCH64 | EM_RISCV);
                let first = file.first_global.min(file.symbols.len()) + start;
                let metas = &file.gsym_meta_all()[start..start + rows as usize];
                let mut k = 0u32;
                for (row, (symbol, m)) in file.symbols[first..].iter().zip(metas).enumerate() {
                    let special = m.len == 0
                        || symbol.sym_type() == STT_TLS
                        || (variant && symbol.st_other & 0x80 != 0)
                        || symbol.binding() == STB_GNU_UNIQUE
                        || symbol.is_common();
                    if special || (!symbol.is_undef() && crate::dropped(file, first + row, mask, excludes)) {
                        refused.store(true, Relaxed);
                        return (counts, lists);
                    }
                    if !symbol.is_undef() {
                        lists[shard_of_hash(m.h)].push((m.c, m.len, task as u32, k));
                        k += 1;
                    }
                }
                counts.push(k);
            }
            (counts, lists)
        })
        .collect();
    if refused.load(Relaxed) {
        return None;
    }
    let mut bases = Vec::with_capacity(tasks.len() + 1);
    let mut names = 0u32;
    for &count in groups.iter().flat_map(|(counts, _)| counts) {
        bases.push(names);
        names = names.checked_add(count)?;
    }
    bases.push(names);
    let bases = &bases;
    let repeated = AtomicBool::new(false);
    let maps: Vec<Shard> = (0..NSHARDS)
        .into_par_iter()
        .map(|shard| {
            let count: usize = groups.iter().map(|(_, lists)| lists[shard].len()).sum();
            let mut table = Shard::with_capacity_in(count, ArenaAlloc::new(storage));
            for (_, lists) in &groups {
                for &(confirm, len, task, k) in &lists[shard] {
                    let entry = table.entry(confirm, |e| e.matches(confirm, len as usize), ShardEntry::table_hash);
                    match entry {
                        hashbrown::hash_table::Entry::Occupied(_) => repeated.store(true, Relaxed),
                        hashbrown::hash_table::Entry::Vacant(vacant) => {
                            vacant.insert(ShardEntry::new(confirm, len, bases[task as usize] + k));
                        }
                    }
                }
            }
            table
        })
        .collect();
    drop(groups);
    if repeated.load(Relaxed) {
        return None;
    }
    // Pass 2: each row's global and each definition's record; each
    // reference leaves a key: its name, its file, and its facts.
    let total = names as usize;
    let mut globals: Vec<Global<'link>> = Vec::with_capacity(total + total / 64 + 4096);
    let mut sections = vec![0u32; if def_sections { total } else { 0 }];
    let mut file_globals: Vec<&'link mut [u32]> = files
        .iter()
        .map(|file| storage.with_arena(|arena| arena.slice_zeroed::<u32>(file.gsym_meta_all().len())))
        .collect();
    let mut work = Vec::with_capacity(tasks.len());
    {
        let (mut rest, mut section_rest) = (&mut globals.spare_capacity_mut()[..total], sections.as_mut_slice());
        let mut slot_rest: Vec<&mut [u32]> = file_globals.iter_mut().map(|slots| &mut **slots).collect();
        for (task, &(index, _, rows)) in tasks.iter().enumerate() {
            let count = (bases[task + 1] - bases[task]) as usize;
            let (run, tail) = std::mem::take(&mut rest).split_at_mut(count);
            rest = tail;
            let take = if section_rest.is_empty() { 0 } else { count };
            let (section_run, section_tail) = std::mem::take(&mut section_rest).split_at_mut(take);
            section_rest = section_tail;
            let (slots, slot_tail) = std::mem::take(&mut slot_rest[index as usize]).split_at_mut(rows as usize);
            slot_rest[index as usize] = slot_tail;
            work.push((task, run, section_run, slots));
        }
    }
    let unknown = AtomicBool::new(false);
    let references: Vec<Vec<u64>> = work
        .into_par_iter()
        .map(|(task, run, section_run, slots)| {
            let (index, start, rows) = tasks[task];
            let (index, start) = (index as usize, start as usize);
            let file = files[index];
            let first = file.first_global.min(file.symbols.len()) + start;
            let metas = &file.gsym_meta_all()[start..start + rows as usize];
            let mut keys = Vec::new();
            let mut at = 0usize;
            for (row, ((slot, symbol), m)) in slots.iter_mut().zip(&file.symbols[first..]).zip(metas).enumerate() {
                if !symbol.is_undef() {
                    *slot = bases[task] + at as u32;
                    let name_start = symbol.st_name as usize;
                    let mut g = Global::undefined(&file.strtab[name_start..name_start + m.len as usize]);
                    g.set_visibility(symbol.st_other & 3);
                    g.set_def(Definition::Section(InputSymbolId::from_usize_unchecked(index, first + row)));
                    g.set_rank(if symbol.binding() == STB_WEAK { RANK_WEAK } else { RANK_STRONG });
                    run[at].write(g);
                    if let Some(section) = section_run.get_mut(at) {
                        *section = file.sym_real_section(first + row).map_or(0, |section| section.get() + 1);
                    }
                    at += 1;
                    continue;
                }
                let found = maps[shard_of_hash(m.h)]
                    .find(m.c, |e| e.matches(m.c, m.len as usize))
                    .map(ShardEntry::global_index);
                let Some(global) = found else {
                    unknown.store(true, Relaxed);
                    continue;
                };
                *slot = global;
                let weak = if symbol.binding() == STB_WEAK { WEAK } else { 0 };
                let facts = u64::from(symbol.sym_type() & 0xf) | weak | u64::from(symbol.st_other & 3) << 5;
                keys.push(u64::from(global) << 32 | (index as u64) << 8 | facts);
            }
            keys
        })
        .collect();
    if unknown.load(Relaxed) {
        return None;
    }
    // SAFETY: the runs partition [0, total) and each wrote all its records.
    unsafe { globals.set_len(total) };
    // Last pass: references' facts onto their names, in file order. The
    // first strong reference is the earliest non-weak one; LLD keeps the
    // first reference's type, GNU the first that is not NOTYPE.
    let mut keys: Vec<u64> = references.into_iter().flatten().collect();
    keys.par_sort_unstable();
    let mut runs: Vec<&[u64]> = keys.chunk_by(|a, b| a >> 32 == b >> 32).collect();
    let mut targets: Vec<&mut Global<'link>> = Vec::with_capacity(runs.len());
    {
        let mut rest = globals.as_mut_slice();
        let mut base = 0usize;
        for run in &runs {
            let global = (run[0] >> 32) as usize;
            let (_, tail) = std::mem::take(&mut rest).split_at_mut(global - base);
            let (target, tail) = tail.split_first_mut().expect("a referenced global");
            targets.push(target);
            rest = tail;
            base = global + 1;
        }
    }
    let demands: Vec<PositionalHistory> = runs
        .par_drain(..)
        .zip(targets)
        .filter_map(|(run, g)| {
            let global = (run[0] >> 32) as usize;
            let file = |key: u64| (key >> 8) as u32 & 0xff_ffff;
            let kind = |key: u64| (key & 0xf) as u8;
            let visibility = run.iter().fold(g.visibility(), |v, &key| merge_visibility(v, (key >> 5 & 3) as u8));
            g.set_visibility(visibility);
            g.or_tls(TLS_PLAIN_REFERENCE);
            let typed = if lld { run.first() } else { run.iter().find(|&&key| kind(key) != STT_NOTYPE) };
            if let Some(&key) = typed {
                g.set_unresolved_type(kind(key));
            }
            let reference = file(*run.iter().find(|&&key| key & WEAK == 0)?) as usize;
            g.set_strong_ref(Some(StrongReference::File(FileId::from_usize_unchecked(reference))));
            let Definition::Section(definition) = g.def() else { return None };
            (reference < definition.file.index()).then(|| PositionalHistory::Demand {
                global: GlobalId::from_usize_unchecked(global),
                file: FileId::from_usize_unchecked(reference),
            })
        })
        .collect();
    let mut positional_history = demands;
    let shard_out = maps
        .into_iter()
        .map(|map| ShardOut {
            map,
            errors: Vec::new(),
            saw_common: false,
            positional_history: std::mem::take(&mut positional_history),
            undefined: Vec::new(),
            tls_candidates: Vec::new(),
            marker: std::marker::PhantomData,
        })
        .collect();
    Some(ResolveMid {
        name_hash_keys: storage.name_hash().keys(),
        globals: bald_resolve_types::GlobalTable::from_vec(globals),
        shard_out,
        file_globals: file_globals.into_iter().map(bytemuck::cast_slice_mut).collect(),
        errors: Vec::new(),
        keyed: None,
        def_sections: sections,
    })
}
