#![forbid(clippy::pub_use)]
pub mod finalize;
pub mod order;
use bald_input_types::GlobalId;
use bald_layout_dyn_select::{ImportFlags, RefFlags};
use bald_layout_types::ImportKind;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
#[inline]
pub fn bit(kind: ImportKind) -> u16 {
    match kind {
        ImportKind::WeakCodeZero => RefFlags::WEAK_CODE_ZERO,
        ImportKind::Direct => RefFlags::DIRECT,
        ImportKind::Got => RefFlags::GOT,
        ImportKind::Tls => RefFlags::TLS,
        ImportKind::PltCall => RefFlags::PLT_CALL,
        ImportKind::PltAddress => RefFlags::PLT_ADDRESS,
        ImportKind::AbsRef => RefFlags::ABS_REF,
        ImportKind::Size => RefFlags::SIZE,
        ImportKind::TextWord => RefFlags::TEXT_WORD,
        ImportKind::NotextDirect => RefFlags::NOTEXT_DIRECT,
    }
}

/// Import flags by global and the order of each import's first reference.
pub fn sparse_imports(per_file: &[bald_reloc_scan::ScanResult]) -> (ImportFlags, Vec<GlobalId>) {
    let mut flags: FxHashMap<GlobalId, RefFlags> = FxHashMap::default();
    let mut order = Vec::new();
    for scan in per_file {
        for &(gidx, kind) in &scan.imports {
            match flags.entry(gidx) {
                Entry::Occupied(entry) => entry.into_mut().set(bit(kind)),
                Entry::Vacant(entry) => {
                    order.push(gidx);
                    entry.insert(RefFlags(bit(kind)));
                }
            }
        }
    }
    (ImportFlags::Sparse(flags), order)
}

/// [`sparse_imports`], for links with many import references; `None` for the rest.
pub fn dense_imports(
    par: &bald_par::Par,
    per_file: &[bald_reloc_scan::ScanResult],
    globals: usize,
) -> Option<(ImportFlags, Vec<GlobalId>)> {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicU16, Ordering};
    const DENSE: usize = 1 << 17;
    let references: usize = per_file.iter().map(|scan| scan.imports.len()).sum();
    if references < DENSE || rayon::current_num_threads() == 1 {
        return None;
    }
    let (kinds, chunk_firsts) = {
        let kinds: Vec<AtomicU16> = par.into_iter(0..globals).map(|_| AtomicU16::new(0)).collect();
        // Chunks of files, in order, list the globals they reference first,
        // while setting each global's kind bits once; a serial pass over those
        // short lists then keeps each global's first chunk.
        let chunk = per_file.len().div_ceil(rayon::current_num_threads()).max(16);
        let chunk_firsts: Vec<Vec<GlobalId>> = par
            .chunks(per_file, chunk)
            .map(|scans| {
                let mut seen = vec![0u64; globals.div_ceil(64)];
                let mut firsts = Vec::new();
                for scan in scans {
                    for &(gidx, kind) in &scan.imports {
                        let index = gidx.index();
                        let bit = bit(kind);
                        if kinds[index].load(Ordering::Relaxed) & bit == 0 {
                            kinds[index].fetch_or(bit, Ordering::Relaxed);
                        }
                        let word = &mut seen[index / 64];
                        if *word & (1 << (index % 64)) == 0 {
                            *word |= 1 << (index % 64);
                            firsts.push(gidx);
                        }
                    }
                }
                firsts
            })
            .collect();
        (kinds, chunk_firsts)
    };
    let mut seen = vec![0u64; globals.div_ceil(64)];
    let mut order = Vec::new();
    for gidx in chunk_firsts.into_iter().flatten() {
        let word = &mut seen[gidx.index() / 64];
        if *word & (1 << (gidx.index() % 64)) == 0 {
            *word |= 1 << (gidx.index() % 64);
            order.push(gidx);
        }
    }
    let flags = RefFlags::from_atomic(kinds);
    Some((ImportFlags::Dense(flags), order))
}
