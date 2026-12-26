//! LLD's diagnostics for symbol-ordering names with no surviving input section.
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_placement::Placement;
use bald_name_table::KeyedMap;
use bald_par::Par;
use bald_resolve_types::{Definition, Resolution};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[expect(clippy::too_many_arguments, reason = "the link's state and the Par its lookups run on")]
pub fn collect(
    par: &Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    files: &[FileRef],
    resolution: &Resolution,
    (lld, dsos, placements): (bool, &[bald_dynamic::SharedObject], &[&mut [Placement]]),
    symbol_order: &bald_symbol_list::SymbolList,
    folded: &FxHashMap<InputSectionId, InputSectionId>,
    warn_missing: bool,
) -> Vec<InputSectionId> {
    // lld reads each name once, at its first line, warning about repeats
    // under --warn-symbol-ordering.
    let mut rank: KeyedMap<&[u8], usize> = KeyedMap::with_capacity_and_hasher(symbol_order.len(), Default::default());
    let mut names: Vec<&[u8]> = Vec::with_capacity(symbol_order.len());
    for name in symbol_order.iter() {
        if rank.contains_key(name) {
            if lld && warn_missing {
                let name = String::from_utf8_lossy(name);
                diagnostics.warn(format_args!("{}: duplicate ordered symbol: {name}", symbol_order.file()));
            }
        } else {
            rank.insert(name, names.len());
            names.push(name);
        }
    }
    let live = |input: InputSectionId| {
        placements[input.file().index()][input.section().index()].out_sec != bald_layout_placement::DROPPED
    };
    let mut ranked: Vec<(usize, InputSectionId)> = Vec::with_capacity(names.len());
    let mut found = vec![false; names.len()];
    // What a name's winning global gives: whether it is a COMMON, and its
    // section. A long list looks up names all over the link's tables.
    let globals: Vec<(bool, Option<InputSectionId>)> = par
        .iter(&names)
        .with_min_len(64)
        .map(|name| {
            let Some(global) = resolution.lookup(name) else {
                return (false, None);
            };
            let section = global.def.section().and_then(|r| {
                let shndx = files[r.file.index()].sym_real_section(r.sym.index())?;
                let input = InputSectionId::new(r.file, shndx);
                Some(folded.get(&input).copied().unwrap_or(input)).filter(|&input| !lld || live(input))
            });
            (matches!(global.def, Definition::Common { .. }), section)
        })
        .collect();
    for (at, (common, section)) in globals.into_iter().enumerate() {
        found[at] = lld && common || section.is_some();
        ranked.extend(section.map(|input| (at, input)));
    }
    let locals: Vec<(usize, InputSectionId, usize)> = par
        .iter(files)
        .enumerate()
        .flat_map_iter(|(fi, obj)| {
            let rank = &rank;
            obj.symbols[..obj.first_global].iter().enumerate().skip(1).filter_map(move |(si, sym)| {
                if sym.st_name == 0 {
                    return None;
                }
                let at = *rank.get(obj.sym_name(sym))?;
                Some((at, InputSectionId::from_usize_unchecked(fi, obj.sym_real_section(si)?.index()), si))
            })
        })
        .collect();
    let mut discarded_locals = Vec::new();
    for (at, input, symbol) in locals {
        found[at] = true;
        let obj = &files[input.file().index()];
        let input = folded.get(&input).copied().unwrap_or(input);
        if !lld || live(input) {
            ranked.push((at, input));
        } else {
            // A local in a discarded section is there, unplaceable.
            discarded_locals.push((obj.name, obj.sym_name(&obj.symbols[symbol])));
        }
    }
    par.sort_by_key(&mut ranked, |&(at, _)| at);
    let mut seen = FxHashSet::with_capacity_and_hasher(ranked.len(), Default::default());
    let wanted = (ranked.into_iter()).filter_map(|(_, section)| seen.insert(section).then_some(section)).collect();
    if warn_missing {
        let mut referrers = Default::default();
        for (name, &found) in names.iter().zip(&found).filter(|(_, found)| !**found) {
            bald_symbol_order_warnings::warn(
                diagnostics,
                (files, dsos, placements),
                &mut referrers,
                resolution,
                (name, found, lld),
                "symbol ordering file",
            );
        }
        for (file, name) in discarded_locals {
            diagnostics
                .warn(format_args!("{file}: unable to order discarded symbol: {}", String::from_utf8_lossy(name)));
        }
    }
    wanted
}
