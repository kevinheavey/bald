//! Wild's symbol model for resolution (rewrite milestones 1-2): every global
//! row of every input gets a position-based id; definitions go into one
//! bucketed name map in input order; each symbol's canonical definition is
//! its name's winner. A name with one definition resolves to it directly;
//! only names with several replay today's precedence rules over them.
use bald_elf_types::SHF_EXCLUDE;
use bald_input_types::{FileRef, InputSymbolId, NAME_SHARDS};
use bald_resolve_side::UniqueState;
use bald_resolve_types::{Definition, Global, RANK_COMMON, RANK_STRONG, RANK_UNDEF, RANK_WEAK};
use rayon::prelude::*;

pub mod check;
pub mod produce;

const BUCKETS: usize = NAME_SHARDS * 4;
const GROUP: usize = 64;
/// No definition: the name is undefined in every loaded input.
pub const NONE: u32 = u32::MAX;
/// No alternatives list.
const SINGLE: u32 = u32::MAX;

/// The definition-selection options that affect a winner.
#[derive(Clone, Copy)]
pub struct Policy {
    /// `-r`: `SHF_EXCLUDE` sections, and their definitions, stay.
    pub relocatable: bool,
    pub lld_duplicates: bool,
    pub allow_multiple_def: bool,
}

pub struct SymbolDb {
    /// `bases[file]`: the id of the file's first global row.
    pub bases: Vec<u32>,
    /// Per symbol, the row standing for its name: its winning definition,
    /// or for a name no input defines, its first row (see `undefined`).
    pub canonical: Vec<u32>,
    /// Bits set at the canonical rows of names no input defines.
    pub undefined: Vec<u64>,
    /// Bits set at the canonical rows of names the plain path cannot take.
    pub flagged: Vec<u64>,
    /// Names defined more than once.
    pub alternatives: usize,
    /// Names no input defines: their canonical row is their first row.
    pub undefined_names: usize,
}

impl SymbolDb {
    /// The input and global row of `id`.
    /// Whether `id` is the canonical row of a name no input defines.
    pub fn is_undefined(&self, id: u32) -> bool {
        self.undefined[id as usize / 64] >> (id % 64) & 1 != 0
    }

    pub fn locate(&self, id: u32) -> (usize, usize) {
        let file = self.bases.partition_point(|&base| base <= id) - 1;
        (file, (id - self.bases[file]) as usize)
    }
}

#[inline]
fn bucket_of(hash: u64) -> usize {
    (hash as usize) % BUCKETS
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

/// A name-map entry: name identity, first definition, alternatives list.
type Entry = (u64, u32, u32, u32);

pub fn build(files: &[FileRef<'_>], discarded: &[Option<Vec<bool>>], policy: Policy) -> SymbolDb {
    let mut bases = Vec::with_capacity(files.len() + 1);
    let mut total = 0u32;
    for file in files {
        bases.push(total);
        total += file.gsym_meta_all().len() as u32;
    }
    bases.push(total);
    // Definitions per group of inputs, by bucket, in input order.
    let groups: Vec<Vec<Vec<(u64, u32, u32)>>> = (0..files.len().div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let mut lists: Vec<Vec<(u64, u32, u32)>> = (0..BUCKETS).map(|_| Vec::new()).collect();
            for index in group * GROUP..((group + 1) * GROUP).min(files.len()) {
                let file = files[index];
                let mask = discarded.get(index).and_then(Option::as_deref);
                let excludes = !policy.relocatable && file.section_features.has_excluded(policy.lld_duplicates);
                let first = file.first_global.min(file.symbols.len());
                for (row, (symbol, m)) in file.symbols[first..].iter().zip(file.gsym_meta_all()).enumerate() {
                    if !symbol.is_undef() && m.len != 0 && !dropped(file, first + row, mask, excludes) {
                        lists[bucket_of(m.h)].push((m.c, m.len, bases[index] + row as u32));
                    }
                }
            }
            lists
        })
        .collect();
    let located = |id: u32| {
        let file = bases.partition_point(|&base| base <= id) - 1;
        (file, files[file].first_global + (id - bases[file]) as usize)
    };
    // Each bucket's map in input order; a name defined more than once gets
    // its definitions listed and its winner chosen by the precedence rules.
    let maps: Vec<(hashbrown::HashTable<Entry>, usize)> = (0..BUCKETS)
        .into_par_iter()
        .map(|bucket| {
            let count: usize = groups.iter().map(|group| group[bucket].len()).sum();
            let mut table: hashbrown::HashTable<Entry> = hashbrown::HashTable::with_capacity(count);
            let mut lists: Vec<Vec<u32>> = Vec::new();
            for group in &groups {
                for &(confirm, len, id) in &group[bucket] {
                    match table.find_mut(confirm, |e| e.0 == confirm && e.1 == len) {
                        Some(entry) => {
                            if entry.3 == SINGLE {
                                entry.3 = lists.len() as u32;
                                lists.push(vec![entry.2]);
                            }
                            lists[entry.3 as usize].push(id);
                        }
                        None => {
                            table.insert_unique(confirm, (confirm, len, id, SINGLE), |e| e.0);
                        }
                    }
                }
            }
            if !lists.is_empty() {
                for entry in table.iter_mut() {
                    if entry.3 != SINGLE {
                        entry.2 = winner(files, &lists[entry.3 as usize], policy, &located);
                    }
                }
            }
            (table, lists.len())
        })
        .collect();
    drop(groups);
    let alternatives = maps.iter().map(|(_, lists)| lists).sum();
    // Canonical: every named row's winner by one lookup.
    let mut canonical: Vec<u32> = vec![NONE; total as usize];
    {
        let mut rest: &mut [u32] = &mut canonical;
        let mut slices = Vec::with_capacity(files.len());
        for file in files {
            let (head, tail) = std::mem::take(&mut rest).split_at_mut(file.gsym_meta_all().len());
            slices.push(head);
            rest = tail;
        }
        slices.into_par_iter().zip(files.par_iter()).for_each(|(slots, file)| {
            for (slot, m) in slots.iter_mut().zip(file.gsym_meta_all()) {
                if m.len == 0 {
                    continue;
                }
                let (table, _) = &maps[bucket_of(m.h)];
                if let Some(entry) = table.find(m.c, |e| e.0 == m.c && e.1 == m.len) {
                    *slot = entry.2;
                }
            }
        });
    }
    let (undefined_names, undefined) = name_undefined(files, &bases, &mut canonical);
    let flagged = flag_names(files, discarded, policy, &bases, &canonical, &undefined, &maps);
    SymbolDb { bases, canonical, undefined, flagged, alternatives, undefined_names }
}

/// Bits at the canonical rows of names that need today's ordered walk: names
/// with several definitions or none, and names with any row whose facts the
/// walk merges in order (TLS, variant calling convention, UNIQUE, COMMON,
/// a definition dropped with its section).
fn flag_names(
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    policy: Policy,
    bases: &[u32],
    canonical: &[u32],
    undefined: &[u64],
    maps: &[(hashbrown::HashTable<Entry>, usize)],
) -> Vec<u64> {
    let flagged: Vec<std::sync::atomic::AtomicU64> =
        undefined.iter().map(|&bits| std::sync::atomic::AtomicU64::new(bits)).collect();
    let flag = |id: u32| {
        flagged[id as usize / 64].fetch_or(1 << (id % 64), std::sync::atomic::Ordering::Relaxed);
    };
    maps.par_iter().for_each(|(table, lists)| {
        if *lists != 0 {
            table.iter().filter(|entry| entry.3 != SINGLE).for_each(|entry| flag(entry.2));
        }
    });
    files.par_iter().enumerate().for_each(|(index, file)| {
        let mask = discarded.get(index).and_then(Option::as_deref);
        let excludes = !policy.relocatable && file.section_features.has_excluded(policy.lld_duplicates);
        let variant = matches!(file.e_machine, bald_elf_types::EM_AARCH64 | bald_elf_types::EM_RISCV);
        let first = file.first_global.min(file.symbols.len());
        for (row, (symbol, m)) in file.symbols[first..].iter().zip(file.gsym_meta_all()).enumerate() {
            let id = canonical[bases[index] as usize + row];
            let special = symbol.sym_type() == bald_elf_types::STT_TLS
                || (variant && symbol.st_other & 0x80 != 0)
                || symbol.binding() == bald_elf_types::STB_GNU_UNIQUE
                || symbol.is_common()
                || (!symbol.is_undef() && dropped(file, first + row, mask, excludes));
            if special && m.len != 0 && id != NONE {
                flag(id);
            }
        }
    });
    flagged.into_iter().map(std::sync::atomic::AtomicU64::into_inner).collect()
}

/// Names no input defines (or whose every definition was dropped) stand at
/// their first row: rows still without a canonical row are grouped by bucket
/// in input order, and each name's first row becomes every row's canonical.
fn name_undefined(files: &[FileRef<'_>], bases: &[u32], canonical: &mut [u32]) -> (usize, Vec<u64>) {
    let groups: Vec<Vec<Vec<(u64, u32, u32)>>> = (0..files.len().div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let mut lists: Vec<Vec<(u64, u32, u32)>> = (0..BUCKETS).map(|_| Vec::new()).collect();
            for index in group * GROUP..((group + 1) * GROUP).min(files.len()) {
                let base = bases[index];
                for (row, m) in files[index].gsym_meta_all().iter().enumerate() {
                    let id = base + row as u32;
                    if m.len != 0 && canonical[id as usize] == NONE {
                        lists[bucket_of(m.h)].push((m.c, m.len, id));
                    }
                }
            }
            lists
        })
        .collect();
    let firsts: Vec<Vec<(u32, u32)>> = (0..BUCKETS)
        .into_par_iter()
        .map(|bucket| {
            let mut table: hashbrown::HashTable<(u64, u32, u32)> = hashbrown::HashTable::new();
            let mut out = Vec::new();
            for group in &groups {
                for &(confirm, len, id) in &group[bucket] {
                    let first = match table.find(confirm, |e| e.0 == confirm && e.1 == len) {
                        Some(entry) => entry.2,
                        None => {
                            table.insert_unique(confirm, (confirm, len, id), |e| e.0);
                            id
                        }
                    };
                    out.push((id, first));
                }
            }
            out
        })
        .collect();
    let mut names = 0;
    let mut undefined = vec![0u64; canonical.len().div_ceil(64)];
    for (id, first) in firsts.into_iter().flatten() {
        if id == first {
            names += 1;
            undefined[id as usize / 64] |= 1 << (id % 64);
        }
        canonical[id as usize] = first;
    }
    (names, undefined)
}

/// The winner among a name's definitions (ids, in input order), by the
/// rules the shard walk applies: binding strength, COMMON, LLD's UNIQUE
/// handling and extraction order among weak definitions. A COMMON winner is
/// the first COMMON that took the name.
#[cold]
fn winner(files: &[FileRef<'_>], ids: &[u32], policy: Policy, located: &impl Fn(u32) -> (usize, usize)) -> u32 {
    let mut global = Global::undefined(b"");
    let mut common = NONE;
    let mut chosen = NONE;
    for &id in ids {
        let (file_idx, symbol_idx) = located(id);
        let file = files[file_idx];
        let symbol = &file.symbols[symbol_idx];
        if symbol.is_common() {
            match global.rank() {
                RANK_STRONG | RANK_COMMON => {}
                RANK_WEAK if global.unique() == UniqueState::SELECTED => {}
                _ => {
                    global.set_def(Definition::Common { size: 0, align: 1 });
                    global.set_rank(RANK_COMMON);
                    common = id;
                }
            }
            continue;
        }
        let source = InputSymbolId::from_usize_unchecked(file_idx, symbol_idx);
        let _ = global.with_mut(|global| {
            bald_resolve_binding::select(
                global,
                source,
                symbol.binding(),
                bald_resolve_binding::DefinitionPolicy {
                    lld_duplicates: policy.lld_duplicates,
                    allow_multiple_def: policy.allow_multiple_def,
                },
                file.origin.extraction_order() != 0,
                |previous| file.origin.loaded_before(files[previous.file.index()].origin),
                |_| {},
            )
        });
        if matches!(global.def(), Definition::Section(selected) if selected == source) {
            chosen = id;
        }
    }
    if matches!(global.def(), Definition::Common { .. }) {
        common
    } else if global.rank() == RANK_UNDEF {
        NONE
    } else {
        chosen
    }
}
