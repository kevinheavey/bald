#![forbid(unsafe_code)]
//! Which of several weak copies of a name Apple's linkers keep: the most
//! visible one, among those the most aligned, and among those the first.
//! ld64.lld keeps the first of all.
//!
//! What chooses between definitions knows their order alone. Here the copies
//! that a better one outranks are marked as losing, so that the first of the
//! rest is the right one.
use bald_macho_ids::InputSymbolId;
use bald_macho_input::MachoObject;
use bald_macho_names::ObjectNames;
use bald_macho_types::N_WEAK_REF;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering::Relaxed};

/// Comes after every rank: no copy has it.
pub const NONE: u8 = u8::MAX;

/// How good the weak copy is that symbol `index` of `object` defines, the
/// least being the best. None for a symbol that is no weak copy, and for an
/// assembler's label, which some sections have for themselves.
///
/// A copy is as aligned as its place in its input section makes it.
#[inline]
pub fn rank(object: &MachoObject<'_>, index: usize) -> Option<u8> {
    let symbol = &object.symbols[index];
    if symbol.is_stab() || !symbol.is_ext() || !symbol.is_weak_def() || !symbol.is_defined_sect() {
        return None;
    }
    if matches!(object.name_start_at(index), b'l' | b'L') {
        return None;
    }
    let section = object.sections.get(object.sym_sect[index].index())?;
    let offset = section.alignment_offset.wrapping_add(symbol.n_value.wrapping_sub(section.addr));
    // Zero has 64 trailing zeros.
    let align = section.align_pow2.min(offset.trailing_zeros()).min(31) as u8;
    let class = if symbol.is_private_ext() {
        1
    } else if symbol.n_desc & N_WEAK_REF != 0 {
        2
    } else {
        0
    };
    Some(class << 5 | (31 - align))
}

/// Mark the outranked copies among `objects`, all of whose names are among
/// the first `name_count`.
pub fn outrank(par: &bald_par::Par, objects: &mut [MachoObject<'_>], names: &ObjectNames, name_count: usize) {
    if objects.iter().filter(|object| object.has_weak_definitions).nth(1).is_none() {
        return;
    }
    mark(par, objects, name_count, |object, symbol| {
        names.get(InputSymbolId::from_indices_unchecked(object, symbol)).index()
    });
}

/// As [`outrank`], for objects whose names have no numbers, unless the
/// `first` copy is to win however good it is.
pub fn outrank_unnumbered(par: &bald_par::Par, first: bool, objects: &mut [MachoObject<'_>]) {
    if first || objects.iter().filter(|object| object.has_weak_definitions).nth(1).is_none() {
        return;
    }
    let mut numbers: FxHashMap<&[u8], u32> = FxHashMap::default();
    let numbered: Vec<FxHashMap<usize, u32>> = (objects.iter())
        .map(|object| {
            (0..if object.has_weak_definitions { object.symbols.len() } else { 0 })
                .filter(|&index| rank(object, index).is_some())
                .map(|index| {
                    let next = numbers.len() as u32;
                    (index, *numbers.entry(object.sym_name(&object.symbols[index])).or_insert(next))
                })
                .collect()
        })
        .collect();
    let count = numbers.len();
    mark(par, objects, count, |object, symbol| numbered[object][&symbol] as usize);
}

/// `name` gives the number of a weak copy's name, by object and symbol.
fn mark(
    par: &bald_par::Par,
    objects: &mut [MachoObject<'_>],
    name_count: usize,
    name: impl Fn(usize, usize) -> usize + Sync,
) {
    let best: Vec<AtomicU8> =
        (par.into_iter(0..name_count).with_min_len(1 << 16)).map(|_| AtomicU8::new(NONE)).collect();
    // The copies of most names are alike, and then none is outranked.
    let unlike = AtomicBool::new(false);
    // Each object's copies, by symbol, name and rank.
    let copies: Vec<Vec<(u32, u32, u8)>> = (par.iter(&*objects).enumerate())
        .map(|(at, object)| {
            let mut copies = Vec::new();
            for index in 0..if object.has_weak_definitions { object.symbols.len() } else { 0 } {
                let Some(rank) = rank(object, index).filter(|_| !object.is_lto_weak_loser(index)) else { continue };
                let name = name(at, index);
                let best = &best[name];
                if best.load(Relaxed) != rank {
                    let before = best.fetch_min(rank, Relaxed);
                    if before != NONE && before != rank {
                        unlike.store(true, Relaxed);
                    }
                }
                copies.push((index as u32, name as u32, rank));
            }
            copies
        })
        .collect();
    if !unlike.into_inner() {
        return;
    }
    par.iter_mut(objects).zip(&copies).for_each(|(object, copies)| {
        let outranked = |&&(_, name, rank): &&(u32, u32, u8)| rank > best[name as usize].load(Relaxed);
        let mut outranked = copies.iter().filter(outranked).map(|&(index, ..)| index as usize).peekable();
        if outranked.peek().is_none() {
            return;
        }
        // What LTO took from native code keeps its atom, and so then do the
        // other losers beside it.
        object.outranked = object.lto_weak_losers.is_none();
        let losers = object.lto_weak_losers.get_or_insert_default();
        losers.extend(outranked);
        losers.sort_unstable();
    });
}
