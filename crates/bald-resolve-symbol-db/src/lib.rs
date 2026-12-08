//! Prototype of Wild's symbol model for go/no-go timing (rewrite milestone 1):
//! every global row of every input gets a position-based id; definitions go
//! into one sharded name map in input order; each symbol's canonical
//! definition is itself, its name's first definition (for a repeated
//! definition), or a lookup (for a reference).
use bald_input_types::{FileRef, NAME_SHARDS};
use rayon::prelude::*;

const BUCKETS: usize = NAME_SHARDS * 4;
const GROUP: usize = 64;

/// The prototype's products, kept only to be measured.
pub struct SymbolDb {
    pub bases: Vec<u32>,
    pub canonical: Vec<u32>,
    pub alternatives: usize,
    pub unresolved: usize,
}

#[inline]
fn bucket_of(hash: u64) -> usize {
    (hash as usize) % BUCKETS
}

pub fn build(files: &[FileRef<'_>]) -> SymbolDb {
    // Ids: each input's global rows from its base.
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
                let first = file.first_global.min(file.symbols.len());
                for (row, (symbol, m)) in file.symbols[first..].iter().zip(file.gsym_meta_all()).enumerate() {
                    if !symbol.is_undef() && m.len != 0 {
                        lists[bucket_of(m.h)].push((m.c, m.len, bases[index] + row as u32));
                    }
                }
            }
            lists
        })
        .collect();
    // Populate each bucket's map in input order; a repeated definition
    // records its name's first.
    let maps: Vec<(hashbrown::HashTable<(u64, u32, u32)>, Vec<(u32, u32)>)> = (0..BUCKETS)
        .into_par_iter()
        .map(|bucket| {
            let count: usize = groups.iter().map(|group| group[bucket].len()).sum();
            let mut table = hashbrown::HashTable::with_capacity(count);
            let mut repeats = Vec::new();
            for group in &groups {
                for &(confirm, len, id) in &group[bucket] {
                    match table.find(confirm, |e: &(u64, u32, u32)| e.0 == confirm && e.1 == len) {
                        Some(&(_, _, first)) => repeats.push((id, first)),
                        None => {
                            table.insert_unique(confirm, (confirm, len, id), |e| e.0);
                        }
                    }
                }
            }
            (table, repeats)
        })
        .collect();
    drop(groups);
    // Canonical: itself, unless a repeated definition or a reference.
    let mut canonical: Vec<u32> = (0..total).into_par_iter().collect();
    let alternatives = maps.iter().map(|(_, repeats)| repeats.len()).sum();
    let unresolved = std::sync::atomic::AtomicUsize::new(0);
    {
        let mut rest: &mut [u32] = &mut canonical;
        let mut slices = Vec::with_capacity(files.len());
        for file in files {
            let (head, tail) = std::mem::take(&mut rest).split_at_mut(file.gsym_meta_all().len());
            slices.push(head);
            rest = tail;
        }
        slices.into_par_iter().zip(files.par_iter()).for_each(|(slots, file)| {
            let first = file.first_global.min(file.symbols.len());
            for ((slot, symbol), m) in slots.iter_mut().zip(&file.symbols[first..]).zip(file.gsym_meta_all()) {
                if !symbol.is_undef() || m.len == 0 {
                    continue;
                }
                let (table, _) = &maps[bucket_of(m.h)];
                match table.find(m.c, |e| e.0 == m.c && e.1 == m.len) {
                    Some(&(_, _, def)) => *slot = def,
                    None => {
                        unresolved.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    }
                }
            }
        });
    }
    for (_, repeats) in &maps {
        for &(id, first) in repeats {
            canonical[id as usize] = first;
        }
    }
    SymbolDb { bases, canonical, alternatives, unresolved: unresolved.into_inner() }
}
