use crate::Inputs;
use bald_pe_incr_boundary_proof::{self as boundary, OutputId};
use bald_pe_incr_model::Resolved;
use bald_pe_incr_roots::{Action, Root};
use bald_pe_write_plan::Def;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Boundary {
    OwnedEnd,
    Empty,
    RustZeroSizedStatic,
}

pub(super) struct Candidate {
    name: u128,
    owner: u32,
    symbol: u32,
    source: u128,
    value: u32,
    rva: u64,
    out: u32,
    boundary: Boundary,
}
/// The section keys of each object asked about often, and how often the
/// others were.
#[derive(Default)]
pub(super) struct Keys(rustc_hash::FxHashMap<usize, Result<Vec<Vec<u8>>, usize>>);

/// How many of an object's keys are found one at a time, each by a pass over
/// the sections before it.
const SINGLE: usize = 8;

impl Keys {
    fn get(&mut self, par: &bald_par::Par, inputs: &Inputs<'_, '_>, oi: usize, si: usize) -> Vec<u8> {
        let known = self.0.entry(oi).or_insert(Err(0));
        if let Err(asked) = known {
            *asked += 1;
            if *asked <= SINGLE {
                return section_key(par, inputs, oi, si);
            }
            *known = Ok(bald_pe_incr_model::keys::section_keys(par, &inputs.objects[oi], &inputs.prepared.comdats[oi]));
        }
        known.as_ref().map_or_else(|_| section_key(par, inputs, oi, si), |keys| keys[si].clone())
    }
}

fn section_key(par: &bald_par::Par, inputs: &Inputs<'_, '_>, oi: usize, si: usize) -> Vec<u8> {
    let object = &inputs.objects[oi];
    let roles = &inputs.prepared.comdats[oi];
    let ordinal = if bald_pe_incr_model::keys::numbered(roles[si]) {
        (0..si)
            .filter(|&before| {
                object.section_name_at(before) == object.section_name_at(si)
                    && bald_pe_incr_model::keys::numbered(roles[before])
            })
            .count()
    } else {
        0
    };
    bald_pe_incr_model::keys::section_key(par, object, roles, si, ordinal)
}
pub(super) fn candidate(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    keys: &mut Keys,
    name: &[u8],
    def: Def,
) -> Option<Candidate> {
    let (oi, symbol) = def.source()?;
    let object = inputs.objects.get(oi)?;
    let sym = object.symbols.get(symbol)?;
    if sym.section_number <= 0 || sym.storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL {
        return None;
    }
    let si = sym.section_number as usize - 1;
    let header = object.sections.get(si)?;
    let size = header.size_of_raw_data.max(header.virtual_size);
    let boundary = match size {
        0 if object.name.contains(".rcgu.o") => Boundary::RustZeroSizedStatic,
        0 => Boundary::Empty,
        n if n == sym.value => Boundary::OwnedEnd,
        _ => return None,
    };
    if object.symbol_name(&sym) != name {
        return None;
    }
    let section_name = object.section_name_at(si);
    if bald_pe_incr_ordered_state::group(section_name).is_some()
        || section_name == b".pdata"
        || section_name.starts_with(b".pdata$")
    {
        return None;
    }
    Some(Candidate {
        name: crate::name_key(name),
        owner: oi as u32,
        symbol: symbol as u32,
        source: crate::name_key(&keys.get(par, inputs, oi, si)),
        value: sym.value,
        rva: def.rva,
        out: def.out.index() as u32,
        boundary,
    })
}

struct Seeds {
    added: Vec<(u128, Resolved)>,
    boundaries: Vec<(u128, u32, u32)>,
    sizes: Vec<(u128, u32)>,
}
/// The names in empty sections nothing relocates against, through any chain
/// of aliases, and no root of the link names (the CRT's `memcpy_$fo$`, in an
/// empty `.bss`): their addresses are unused, and what follows them is no
/// boundary to keep.
fn unused(par: &bald_par::Par, inputs: &Inputs<'_, '_>, candidates: &[Candidate]) -> rustc_hash::FxHashSet<u128> {
    use rayon::prelude::*;
    let p = inputs.prepared;
    let mut aliases: rustc_hash::FxHashMap<&[u8], Vec<&[u8]>> = rustc_hash::FxHashMap::default();
    for (from, to) in (p.symbols.alternate_by_source.iter().chain(&p.symbols.coff_weak_by_source))
        .map(|(&from, &to)| (from, to))
        .chain(p.symbols.directive_aliases.iter().chain(&p.symbols.weak_aliases).copied())
    {
        aliases.entry(to).or_default().push(from);
    }
    let unowned = candidates.iter().filter(|c| c.boundary != Boundary::OwnedEnd).map(|candidate| {
        let object = &inputs.objects[candidate.owner as usize];
        (object.symbol_name(&object.symbols.at(candidate.symbol as usize)), candidate.name)
    });
    let names = last_reaching(unowned, &aliases);
    let mut unused: rustc_hash::FxHashSet<u128> = names.values().copied().collect();
    for (name, key) in &names {
        if (inputs.rooted)(name) {
            unused.remove(key);
        }
    }
    let used: Vec<u128> = par
        .iter(inputs.objects)
        .flat_map_iter(|object| {
            let wanted: rustc_hash::FxHashMap<usize, u128> = (object.symbols.iter().enumerate())
                .filter_map(|(i, symbol)| names.get(object.symbol_name(&symbol)).map(|&key| (i, key)))
                .collect();
            let mut used = Vec::new();
            if !wanted.is_empty() {
                for si in 0..object.sections.len() {
                    used.extend(object.relocs(si).filter_map(|reloc| wanted.get(&reloc.symbol.index()).copied()));
                }
            }
            used
        })
        .collect();
    for key in used {
        unused.remove(&key);
    }
    unused
}

/// Each name an unowned candidate goes by, and the key of the last candidate
/// that goes by it. From the last candidate on, a name already reached needs
/// no second walk: a later candidate has it and all that leads to it.
fn last_reaching<'n>(
    candidates: impl DoubleEndedIterator<Item = (&'n [u8], u128)>,
    aliases: &rustc_hash::FxHashMap<&'n [u8], Vec<&'n [u8]>>,
) -> rustc_hash::FxHashMap<&'n [u8], u128> {
    let mut names = rustc_hash::FxHashMap::default();
    let mut reached = Vec::new();
    for (name, key) in candidates.rev() {
        reached.push(name);
        while let Some(name) = reached.pop() {
            if let std::collections::hash_map::Entry::Vacant(entry) = names.entry(name) {
                entry.insert(key);
                reached.extend(aliases.get(name).into_iter().flatten());
            }
        }
    }
    names
}

/// Only the initial recording can populate the immutable seed directory.
/// Applying later patches leaves the sealed seeds intact.
pub(super) fn finish(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    keys: &mut Keys,
    candidates: Vec<Candidate>,
    mut rows: Vec<Root>,
) -> crate::Recorded {
    let seeds = record(par, inputs, keys, candidates, &mut rows);
    let roots = bald_pe_incr_roots::Roots::record_seeded(rows.into_iter(), seeds.sizes, seeds.boundaries);
    crate::Recorded { roots: (!roots.is_empty()).then(|| Box::new(roots)), added: seeds.added }
}

fn record(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    keys: &mut Keys,
    mut candidates: Vec<Candidate>,
    roots: &mut Vec<Root>,
) -> Seeds {
    if candidates.iter().any(|c| c.boundary != Boundary::OwnedEnd) {
        let unused = unused(par, inputs, &candidates);
        candidates.retain(|c| !unused.contains(&c.name));
    }
    if candidates.is_empty() {
        return Seeds { added: Vec::new(), boundaries: Vec::new(), sizes: Vec::new() };
    }
    candidates.sort_unstable_by_key(|c| (c.out, c.rva));
    let mut added = BTreeMap::new();
    let mut boundaries = Vec::new();
    let mut sizes = BTreeMap::new();
    candidates.retain(|candidate| {
        if candidate.boundary != Boundary::OwnedEnd {
            return true;
        }
        let oi = candidate.owner as usize;
        let object = &inputs.objects[oi];
        let symbol = &object.symbols.at(candidate.symbol as usize);
        let si = symbol.section_number as usize - 1;
        let placement = inputs.prepared.placements[oi][si];
        let key = keys.get(par, inputs, oi, si);
        let binding = bald_pe_incr_names::private_key(candidate.owner, &key);
        let start = inputs.prepared.outsecs[placement.out.index()].rva + placement.off;
        let out = placement.out.index() as u32;
        let header = &object.sections[si];
        added.insert(binding, Resolved::Defined { rva: start, out });
        sizes.insert(binding, header.size_of_raw_data.max(header.virtual_size));
        roots.push(Root {
            key: binding,
            action: Action::PrivateSection { owner: candidate.owner, section: candidate.source },
        });
        roots.push(Root { key: candidate.name, action: Action::Alias(binding) });
        roots.push(Root {
            key: candidate.name,
            action: Action::SectionBoundary {
                owner: candidate.owner,
                section: candidate.source,
                symbol: Some(candidate.symbol),
            },
        });
        boundaries.push((candidate.name, candidate.value, candidate.value));
        false
    });
    if candidates.is_empty() {
        return Seeds { added: added.into_iter().collect(), boundaries, sizes: sizes.into_iter().collect() };
    }
    let boundary_outputs: std::collections::BTreeSet<_> = candidates.iter().map(|c| c.out).collect();
    let mut bound = std::collections::BTreeSet::new();
    let mut positive = Vec::new();
    for (oi, object) in inputs.objects.iter().enumerate() {
        for (si, placement) in inputs.prepared.placements[oi].iter().enumerate() {
            let header = &object.sections[si];
            if boundary_outputs.contains(&(placement.out.index() as u32))
                && !placement.dropped()
                && !placement.folded
                && header.size_of_raw_data.max(header.virtual_size) != 0
            {
                positive.push((
                    placement.out.index() as u32,
                    inputs.prepared.outsecs[placement.out.index()].rva + placement.off,
                    oi,
                    si,
                ));
            }
        }
    }
    positive.sort_unstable();
    for &(out, start, oi, si) in &positive {
        let header = &inputs.objects[oi].sections[si];
        let size = u64::from(header.size_of_raw_data.max(header.virtual_size));
        let first = candidates.partition_point(|c| (c.out, c.rva) < (out, start));
        for candidate in candidates[first..].iter().take_while(|c| c.out == out && c.rva < start + size) {
            // A value on an empty section may reach beyond an intervening
            // body. Residue equality alone does not prove that distance.
            let base = candidate.rva.checked_sub(u64::from(candidate.value)).unwrap();
            let first = positive.partition_point(|row| (row.0, row.1) < (out, base));
            if positive.get(first).is_none_or(|row| (row.0, row.2, row.3) != (out, oi, si)) {
                continue;
            }
            let key = keys.get(par, inputs, oi, si);
            let binding = bald_pe_incr_names::private_key(oi as u32, &key);
            if inputs.names.search(binding).is_ok() {
                roots.push(Root { key: candidate.name, action: Action::Unknown });
                continue;
            }
            added.insert(binding, Resolved::Defined { rva: start, out });
            sizes.insert(binding, u32::try_from(size).expect("COFF size fits u32"));
            roots.push(Root {
                key: binding,
                action: Action::PrivateSection { owner: oi as u32, section: crate::name_key(&key) },
            });
            roots.push(Root { key: candidate.name, action: Action::Alias(binding) });
            bound.insert(candidate.name);
            roots.push(Root {
                key: candidate.name,
                action: Action::BoundarySource {
                    owner: candidate.owner,
                    section: candidate.source,
                    symbol: Some(candidate.symbol),
                },
            });
            boundaries.push((
                candidate.name,
                candidate.value,
                u32::try_from(candidate.rva - start).expect("COFF contribution offset fits u32"),
            ));
        }
    }
    let mut unknown_outputs = std::collections::BTreeSet::new();
    // A Rust static of no size names no boundary: rustc relies on no
    // static's place beside another, as a C marker can on its neighbour's
    // end. Its own name stays unknown, so a patch of its object links in
    // full; taken for a boundary, it made every patch touching its output
    // decline (petgraph's `DUMMY` in `.rdata`: no edit of rust-analyzer
    // patched).
    for candidate in candidates.iter().filter(|c| !bound.contains(&c.name)) {
        roots.push(Root { key: candidate.name, action: Action::Unknown });
        if candidate.boundary != Boundary::RustZeroSizedStatic {
            unknown_outputs.insert(candidate.out);
        }
    }
    // A zero-sized boundary can denote padding or another owner's storage.
    // Stable names alone do not prove that relation after alignment/order drift.
    // A Rust zero-sized static is no such boundary (above): its output needs no
    // proof of its owners' order and residues. With one, every owner of the
    // output had a topology row, so a patch adding a codegen unit with any
    // `.rdata` declined, as did one moving an object's `.rdata` residues (all
    // eight candidates of ruff's dev link were such statics).
    let topology_outputs: std::collections::BTreeSet<u32> =
        candidates.iter().filter(|c| c.boundary != Boundary::RustZeroSizedStatic).map(|c| c.out).collect();
    for output in boundary_outputs.into_iter().filter(|output| topology_outputs.contains(output)) {
        if unknown_outputs.contains(&output) {
            roots.push(Root { key: boundary::output_key(OutputId(output)).0, action: Action::Unknown });
        }
        let alignment = u32::try_from(inputs.prepared.outsecs[output as usize].align).unwrap();
        roots.push(Root {
            key: boundary::output_key(OutputId(output)).0,
            action: Action::TopologyOutput { output, alignment },
        });
        // Each object's shape in parallel: a Debug link has hundreds of
        // objects of tens of thousands of sections each.
        use bald_par::ParIteratorExt;
        use rayon::prelude::*;
        let shapes: Vec<boundary::BoundaryShape> = (par.iter(inputs.objects).enumerate())
            .map_par(|par, (owner, object)| {
                let lookup = |name: &[u8]| {
                    let base = bald_pe_write_plan::canonical(name);
                    inputs
                        .merges
                        .binary_search_by(|(n, _)| n.as_slice().cmp(base))
                        .ok()
                        .map(|at| inputs.merges[at].1)
                        .or_else(|| {
                            inputs
                                .prepared
                                .out_index
                                .get(base)
                                .map(|&out| inputs.prepared.canonical(out).index() as u32)
                        })
                };
                boundary::shape_selected(
                    par,
                    object,
                    &inputs.prepared.comdats[owner],
                    OutputId(output),
                    alignment,
                    lookup,
                    |si| {
                        let placement = inputs.prepared.placements[owner][si];
                        placement.dropped()
                            || placement.folded
                            || inputs.prepared.canonical(placement.out).index() as u32 == output
                    },
                )
            })
            .collect();
        for (owner, shape) in shapes.into_iter().enumerate() {
            roots.push(Root {
                key: boundary::owner_key(boundary::OwnerId(owner as u32), OutputId(output)).0,
                action: Action::Topology {
                    owner: owner as u32,
                    output: output.try_into().unwrap(),
                    alignment,
                    shape: shape.0,
                },
            });
        }
    }
    Seeds { added: added.into_iter().collect(), boundaries, sizes: sizes.into_iter().collect() }
}

#[cfg(test)]
mod tests {
    use super::last_reaching;
    use rustc_hash::{FxHashMap, FxHashSet};

    /// One walk per candidate, each overwriting what the ones before found.
    fn by_candidate<'n>(
        candidates: &[(&'n [u8], u128)],
        aliases: &FxHashMap<&'n [u8], Vec<&'n [u8]>>,
    ) -> FxHashMap<&'n [u8], u128> {
        let mut names = FxHashMap::default();
        for &(name, key) in candidates {
            names.insert(name, key);
            let mut seen = FxHashSet::from_iter([name]);
            let mut reached = vec![name];
            while let Some(target) = reached.pop() {
                for &from in aliases.get(target).into_iter().flatten() {
                    if seen.insert(from) {
                        names.insert(from, key);
                        reached.push(from);
                    }
                }
            }
        }
        names
    }

    #[test]
    fn the_last_candidate_an_alias_reaches_wins() {
        let names: Vec<[u8; 1]> = (0..12).map(|i| [b'a' + i]).collect();
        let mut state = 1u32;
        let mut next = |n: usize| {
            state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
            (state >> 16) as usize % n
        };
        // Cycles, shared targets, and candidates named twice.
        for _ in 0..2000 {
            let mut aliases: FxHashMap<&[u8], Vec<&[u8]>> = FxHashMap::default();
            for _ in 0..next(16) {
                aliases.entry(&names[next(12)]).or_default().push(&names[next(12)]);
            }
            let candidates: Vec<(&[u8], u128)> = (0..next(8)).map(|i| (&names[next(12)][..], i as u128)).collect();
            assert_eq!(last_reaching(candidates.iter().copied(), &aliases), by_candidate(&candidates, &aliases));
        }
    }

    /// Minutes if each candidate walked the rest of the chain again.
    #[test]
    fn a_chain_of_aliased_candidates_is_walked_once() {
        let names: Vec<[u8; 4]> = (0..200_000u32).map(u32::to_le_bytes).collect();
        let aliases = names.windows(2).map(|pair| (&pair[0][..], vec![&pair[1][..]])).collect();
        let candidates = names.iter().enumerate().map(|(i, name)| (&name[..], i as u128));
        assert_eq!(last_reaching(candidates.clone(), &aliases), candidates.collect());
    }
}
