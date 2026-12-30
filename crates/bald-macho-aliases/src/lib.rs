use bald_macho_names::{NameId, NameTable};
use bald_macho_types::{N_ARM_THUMB_DEF, N_EXT, N_PEXT, Nlist64};
use rustc_hash::{FxHashMap, FxHashSet};

/// Expand aliases of the supplied definitions: each is global unless the
/// export lists hide it, whatever its target's visibility. A patch
/// supplies only changed definitions; unrelated aliases produce no entries.
pub fn collect(
    aliases: &[(String, String)],
    definition: impl Fn(&[u8]) -> Option<Nlist64>,
    exported: impl Fn(&[u8]) -> bool,
    discard_locals: bool,
) -> Vec<(&[u8], Nlist64)> {
    let mut result = Vec::with_capacity(aliases.len());
    let mut generated: FxHashMap<&[u8], Nlist64> =
        FxHashMap::with_capacity_and_hasher(aliases.len(), Default::default());
    // A worklist: an alias waits on its target's name and resumes once that
    // resolves, as an alias chain can be tens of thousands long.
    let mut waiting: FxHashMap<&[u8], Vec<usize>> = FxHashMap::default();
    let mut queue: std::collections::VecDeque<usize> = (0..aliases.len()).collect();
    while let Some(index) = queue.pop_front() {
        let (real, alias) = (aliases[index].0.as_bytes(), aliases[index].1.as_bytes());
        let Some(mut symbol) = generated.get(real).copied().or_else(|| definition(real)) else {
            waiting.entry(real).or_default().push(index);
            continue;
        };
        generated.insert(alias, symbol);
        queue.extend(waiting.remove(alias).into_iter().flatten());
        // ld64 makes a command-line alias global, even of a hidden
        // definition; only the export lists hide it.
        let hidden = !exported(alias);
        if hidden && discard_locals {
            continue;
        }
        symbol.n_strx = 0;
        if hidden {
            symbol.n_type = (symbol.n_type & !N_EXT) | N_PEXT;
            // A Thumb definition's alias stays Thumb.
            symbol.n_desc &= N_ARM_THUMB_DEF;
        } else {
            symbol.n_type = (symbol.n_type & !N_PEXT) | N_EXT;
        }
        result.push((alias, symbol));
    }
    result
}

/// Include every alias of a touched definition, regardless of chain order.
pub fn expand_names<'a>(names: &mut FxHashSet<&'a [u8]>, aliases: &'a [(String, String)]) {
    if names.is_empty() {
        return;
    }
    let mut unresolved = 0;
    // Ordinary forward chains finish in one scan; an unproductive scan also
    // proves closure. Keep these paths free of dependency-index allocations.
    for _ in 0..2 {
        let before = names.len();
        unresolved = 0;
        for (real, alias) in aliases {
            if names.contains(real.as_bytes()) {
                names.insert(alias.as_bytes());
            } else {
                unresolved += 1;
            }
        }
        if unresolved == 0 || names.len() == before {
            return;
        }
    }
    // After repeated productive scans, visit each remaining edge once instead
    // of rescanning the whole alias list for every link in a reversed chain.
    // Every still-missing target had an unresolved source in the last scan.
    // That count bounds both structures without another sizing pass.
    let mut dependents: FxHashMap<&[u8], usize> = FxHashMap::with_capacity_and_hasher(unresolved, Default::default());
    let mut edges = Vec::with_capacity(unresolved);
    for (real, alias) in aliases {
        if !names.contains(alias.as_bytes()) {
            let next = dependents.insert(real.as_bytes(), edges.len());
            edges.push((alias.as_bytes(), next.unwrap_or(usize::MAX)));
        }
    }
    let mut ready: Vec<_> = dependents.keys().copied().filter(|name| names.contains(name)).collect();
    while let Some(real) = ready.pop() {
        if let Some(mut edge) = dependents.remove(real) {
            while edge != usize::MAX {
                let (alias, next) = edges[edge];
                if names.insert(alias) {
                    ready.push(alias);
                }
                edge = next;
            }
        }
    }
}

/// `forward` over the pairs whose names are both in the table.
pub fn known(aliases: &[(String, String)], names: &NameTable<'_>) -> Vec<(NameId, NameId)> {
    let id = |name: &String| names.find(name.as_bytes());
    forward(aliases.iter().filter_map(|(real, alias)| id(real).zip(id(alias))).collect())
}

/// The (real name, alias) pairs with each one after the pair that makes its
/// real name, so that one pass settles a chain listed in any order. Pairs on
/// a cycle, or that lead to one, come last, in list order.
pub fn forward<T: Copy + Eq + std::hash::Hash>(pairs: Vec<(T, T)>) -> Vec<(T, T)> {
    let made: FxHashMap<T, usize> = pairs.iter().enumerate().map(|(index, &(_, alias))| (alias, index)).collect();
    if pairs.iter().enumerate().all(|(index, (real, _))| made.get(real).is_none_or(|&at| at < index)) {
        return pairs;
    }
    let mut order = Vec::with_capacity(pairs.len());
    let mut waiting: FxHashMap<T, Vec<usize>> = FxHashMap::default();
    for (index, (real, _)) in pairs.iter().enumerate() {
        if made.contains_key(real) {
            waiting.entry(*real).or_default().push(index);
        } else {
            order.push(index);
        }
    }
    let mut next = 0;
    while next < order.len() {
        order.extend(waiting.remove(&pairs[order[next]].1).into_iter().flatten());
        next += 1;
    }
    let mut rest: Vec<usize> = waiting.into_values().flatten().collect();
    rest.sort_unstable();
    order.into_iter().chain(rest).map(|index| pairs[index]).collect()
}

/// What each alias refers to in the end, as an alias may name another. A
/// cycle has no end: its names stand for themselves, and what leads to it
/// for the first of them it meets.
pub fn targets(aliases: &[(String, String)]) -> FxHashMap<&str, &str> {
    let mut targets: FxHashMap<&str, &str> =
        aliases.iter().map(|(real, alias)| (alias.as_str(), real.as_str())).collect();
    for (_, alias) in aliases {
        let mut end = alias.as_str();
        // Brent's search: a name on a cycle meets the last one marked again.
        let (mut mark, mut steps, mut limit) = (end, 0usize, 1usize);
        while let Some(&real) = targets.get(end).filter(|&&real| real != end) {
            end = real;
            if end == mark {
                while let Some(real) = targets.get_mut(end).filter(|real| **real != end) {
                    end = std::mem::replace(real, end);
                }
                (end, mark, steps, limit) = (alias, alias, 0, 1);
                continue;
            }
            steps += 1;
            if steps == limit {
                (mark, steps, limit) = (end, 0, limit * 2);
            }
        }
        // Later aliases may share the chain: point all of it at its end.
        let mut at = alias.as_str();
        while at != end
            && let Some(real) = targets.get_mut(at)
        {
            at = std::mem::replace(real, end);
        }
    }
    targets
}

pub mod resolve;
pub mod settle;

pub mod strength;

/// Of the pairs an object marks hidden, those selection kept in `aliases`.
pub fn kept(hidden: Vec<(String, String)>, aliases: &[(String, String)]) -> Vec<(String, String)> {
    if hidden.is_empty() {
        return hidden;
    }
    let kept: FxHashSet<&(String, String)> = aliases.iter().collect();
    hidden.into_iter().filter(|pair| kept.contains(pair)).collect()
}

/// The definitions of the names in `aliases`, the only ones selecting an
/// alias asks for: whether each is weak, and its object's position from 1. A
/// strong definition replaces a weak one; otherwise the first is kept.
pub fn definitions<'link>(
    par: &bald_par::Par,
    aliases: &[(String, String)],
    objects: &[bald_macho_input::MachoObject<'link>],
) -> rustc_hash::FxHashMap<&'link [u8], (bool, usize)> {
    use rayon::iter::ParallelIterator as _;
    let named: rustc_hash::FxHashSet<u64> = (aliases.iter())
        .flat_map(|(real, alias)| [real, alias])
        .map(|name| bald_macho_input::SymbolName::new(name.as_bytes()).raw_hash())
        .collect();
    let found: Vec<Vec<(&[u8], bool)>> = (par.iter(objects))
        .map(|object| {
            (object.symbols.iter().enumerate())
                .filter(|(_, symbol)| {
                    !symbol.is_stab() && symbol.is_ext() && (symbol.is_defined_sect() || symbol.is_absolute())
                })
                .filter(|&(index, _)| named.contains(&object.symbol_hash(index)))
                .map(|(_, symbol)| (object.sym_name(symbol), symbol.is_weak_def()))
                .collect()
        })
        .collect();
    let mut definitions = rustc_hash::FxHashMap::default();
    for (position, names) in found.into_iter().enumerate() {
        for (name, weak) in names {
            let entry = definitions.entry(name).or_insert((weak, position + 1));
            if entry.0 && !weak {
                *entry = (weak, position + 1);
            }
        }
    }
    definitions
}
