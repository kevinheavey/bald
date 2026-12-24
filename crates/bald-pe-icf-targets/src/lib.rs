#![forbid(unsafe_code)]

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL, SymbolId};
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::{Candidates, Node, Target};
use bald_pe_names::names::NONE;
use bald_pe_section_gc::gc;
use bald_pe_write_types::InputSectionRef;
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

mod weak;

/// The section of the function that an unwind row starts at.
///
/// MSVC gives a `catch` block a section of its own, but associates that
/// block's unwind data with the function around it. Blocks with the same code
/// can need different cleanups, so a row also belongs to the code it describes.
/// (LLD goes by association alone and folds such blocks.)
fn described_function(object: &CoffObject<'_>, row: usize) -> Option<usize> {
    let start = object.relocs(row).find(|reloc| reloc.virtual_address == 0)?;
    let symbol = object.symbols.get(start.symbol.index())?;
    let section = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
    (section < object.sections.len()).then_some(section)
}

/// Nodes to a job.
const NODES: usize = 4096;

/// Gives each node its range of `children`, which are in the order of the nodes.
pub fn attach_children(par: &bald_par::Par, nodes: &mut [Node], children: &[(u32, Target<'_>)]) {
    assert!(u32::try_from(children.len()).is_ok(), "too many PE ICF associations");
    par.chunks_mut(nodes, NODES).enumerate().for_each(|(chunk, nodes)| {
        let first = (chunk * NODES) as u32;
        let mut start = children.partition_point(|&(owner, _)| owner < first);
        for (owner, node) in (first..).zip(nodes) {
            let count = children[start..].iter().take_while(|child| child.0 == owner).count();
            node.children = start as u32..(start + count) as u32;
            start += count;
        }
    });
}

#[expect(clippy::too_many_arguments, reason = "resolve's arguments and the Par its work needs")]
pub fn resolve<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat<'a>>>],
    kept: &[Vec<bool>],
    shared_definitions: Option<gc::Definitions<'a>>,
    candidates: &mut Candidates<'a>,
    phase: &mut dyn FnMut(&str),
    command_absolute_values: &[u64],
    imports: &[bald_coff_archive::ShortImport],
) -> Vec<Target<'a>> {
    let Candidates { ids, nodes, classes, children, .. } = candidates;
    let classes = &*classes;
    // Whether each class has a member besides the one that names it.
    let shared: Vec<AtomicBool> = par.into_iter(0..nodes.len()).map(|_| AtomicBool::new(false)).collect();
    let foldable = |node: usize| classes[node] as usize != node || shared[node].load(Relaxed);
    let target_count;
    let section_target = {
        // Initial singleton classes can never fold or change representative.
        // Their outgoing relocations cannot influence another class, so resolve
        // targets only for candidates that still need an exact refinement pass.
        par.iter(classes).enumerate().for_each(|(node, &class)| {
            // Load first: a large class would otherwise contend on one line.
            if class as usize != node && !shared[class as usize].load(Relaxed) {
                shared[class as usize].store(true, Relaxed);
            }
        });
        // Number each chunk's targets from zero, then add the chunks before.
        let counts: Vec<usize> = par
            .chunks_mut(nodes, NODES)
            .enumerate()
            .map(|(chunk, nodes)| {
                let mut count = 0;
                for (index, node) in nodes.iter_mut().enumerate() {
                    let len = if foldable(chunk * NODES + index) { node.targets.len() } else { 0 };
                    node.targets = count..count + len;
                    count += len;
                }
                count
            })
            .collect();
        let mut total = 0;
        let bases: Vec<usize> = (counts.into_iter())
            .map(|count| {
                total += count;
                total - count
            })
            .collect();
        target_count = total;
        par.chunks_mut(nodes, NODES).zip(bases).for_each(|(nodes, base)| {
            for node in nodes {
                node.targets = node.targets.start + base..node.targets.end + base;
            }
        });
        |input: InputSectionRef, value| {
            let id = ids[input.object().index()][input.section().index()];
            id.get().map_or(Target::Section(input, value), |id| Target::Candidate(id, value))
        }
    };
    let mut definitions = if let Some(shared) = shared_definitions {
        let definitions = shared.into_icf(par, kept, |definition| match definition {
            gc::LiveDefinition::Section(input, value) => section_target(input, value),
            gc::LiveDefinition::Absolute(value) => Target::Absolute(value),
        });
        phase("pe-icf-reused-definitions");
        definitions
    } else {
        let definition_groups: Vec<Vec<_>> = par
            .iter(objects)
            .enumerate()
            .map(|(oi, object)| {
                object
                    .symbols
                    .iter()
                    .filter_map(|symbol| {
                        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
                            return None;
                        }
                        let target = if symbol.section_number > 0 {
                            let si = symbol.section_number as usize - 1;
                            // A section past the table is malformed input,
                            // which relocation resolution reports.
                            if !kept[oi].get(si).copied().unwrap_or(false)
                                || roles[oi][si]
                                    .is_some_and(|role| role.replaces_name_with(|| object.symbol_name(symbol)))
                                || object.is_droppable_section(si)
                            {
                                return None;
                            }
                            section_target(InputSectionRef::from_indices_unchecked(oi, si), symbol.value)
                        } else if symbol.section_number == IMAGE_SYM_ABSOLUTE {
                            Target::Absolute(u64::from(symbol.value))
                        } else {
                            return None;
                        };
                        Some((object.symbol_name(symbol), target))
                    })
                    .collect()
            })
            .collect();
        let definitions = bald_pe_names::names::NameMap::from_groups(par, &definition_groups, |old, new| {
            if matches!(old, Target::Absolute(_)) && !matches!(new, Target::Absolute(_)) {
                *old = new;
            }
        });
        drop(definition_groups);
        definitions
    };
    phase("pe-icf-definitions");
    // A command absolute replaces native bindings, and repeated values keep
    // their last definition. The COFF carrier's low word is never its identity.
    let mut overrides_inputs = false;
    if let Some(command) = objects.first().filter(|object| bald_coff_types::SyntheticObject::Defsym.is(&object.name)) {
        for (index, symbol) in command.symbols.iter().enumerate() {
            let name = command.symbol_name(symbol);
            let value = command_absolute_values.get(index).copied().unwrap_or(u64::from(symbol.value));
            let target = Target::Absolute(value);
            if definitions.get(name) != Some(&target) {
                overrides_inputs |= matches!(definitions.get(name), Some(Target::Section(..) | Target::Candidate(..)));
                definitions.insert(name, target);
            }
        }
    }
    // Parallel first touch avoids a serial pass over the relocation table.
    let nodes_per_job = 64;
    // The targets that weak aliases may lead further, in order.
    let named: Vec<usize>;
    let mut targets: Vec<_> = par.into_iter(0..target_count).with_min_len(8192).map(|_| Target::Absolute(0)).collect();
    {
        // Prefix sums make every consecutive group of nodes own one range.
        // Split at group boundaries instead of maintaining a slice per node.
        let mut rest = targets.as_mut_slice();
        let jobs: Vec<_> = nodes
            .chunks(nodes_per_job)
            .map(|group| {
                let first = group[0].targets.start;
                let len = group.last().unwrap().targets.end - first;
                let (chunk, tail) = std::mem::take(&mut rest).split_at_mut(len);
                rest = tail;
                (group, first, chunk)
            })
            .collect();
        assert!(rest.is_empty());
        named = par
            .into_iter(jobs)
            .flat_map_iter(|(group, first, chunk)| {
                let mut named = Vec::new();
                // Remember only the previous binding, never its symbol's offset.
                // Resolve command overrides before using it and exclude local-only
                // COMDATs whose bindings depend on the symbol's name and class.
                let mut local = None::<(InputSectionRef, Option<u32>)>;
                for node in group.iter().filter(|node| !node.targets.is_empty()) {
                    let oi = node.input.object().index();
                    let object = &objects[oi];
                    let names = definitions.id_table().and_then(|table| object.name_ids(table));
                    let mut resolve = |symbol_id: SymbolId| {
                        // Malformed indices, which relocation resolution reports,
                        // name nothing.
                        let Some(symbol) = object.symbols.get(symbol_id.index()) else {
                            return Target::Name(b"");
                        };
                        if symbol.section_number > 0 {
                            if overrides_inputs
                                && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                                && let Some(target @ Target::Absolute(_)) = definitions.get(object.symbol_name(symbol))
                            {
                                return *target;
                            }
                            let si = symbol.section_number as usize - 1;
                            let input = InputSectionRef::from_indices_unchecked(oi, si);
                            if let Some((previous, id)) = local
                                && input == previous
                            {
                                return id.map_or(Target::Section(input, symbol.value), |id| {
                                    Target::Candidate(id, symbol.value)
                                });
                            }
                            // The candidate builder already checked liveness and
                            // discardability for every section it gave an id.
                            if let Some(id) = ids[oi].get(si).map(|entry| entry.get())
                                && (id.is_some() || (kept[oi][si] && !object.is_droppable_section(si)))
                            {
                                if let Some(role @ (Comdat::LocalOnly { .. } | Comdat::LocalOnlyAssociative { .. })) =
                                    roles[oi][si]
                                {
                                    if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL
                                        || !role.replaces_name_with(|| object.symbol_name(symbol))
                                    {
                                        return section_target(input, symbol.value);
                                    }
                                } else {
                                    local = Some((input, id));
                                    return id.map_or(Target::Section(input, symbol.value), |id| {
                                        Target::Candidate(id, symbol.value)
                                    });
                                }
                            }
                        } else if symbol.section_number == IMAGE_SYM_ABSOLUTE
                            && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL
                        {
                            return Target::Absolute(u64::from(symbol.value));
                        }
                        let name = object.symbol_name(symbol);
                        let id = names.and_then(|ids| ids.get(symbol_id.index())).filter(|&&id| id != NONE);
                        if let Some(&target) = definitions.get_at(id.map(|&id| id as usize), name) {
                            return target;
                        }
                        // A weak name may have a different absolute fallback in each
                        // object, even when its external spelling is identical.
                        if let Some(fallback) =
                            object.weak_fallback_index(symbol_id).and_then(|id| object.symbols.get(id.index()))
                            && fallback.section_number == IMAGE_SYM_ABSOLUTE
                        {
                            return Target::Absolute(u64::from(fallback.value));
                        }
                        Target::Name(name)
                    };
                    let relocs = object.relocs(node.input.section().index());
                    assert_eq!(relocs.len(), node.targets.len());
                    let base = node.targets.start - first;
                    let resolved = relocs.map(|reloc| resolve(reloc.symbol));
                    for (at, value) in (base..).zip(resolved) {
                        chunk[at] = value;
                        if matches!(value, Target::Name(name) if weak::followed(name)) {
                            named.push(first + at);
                        }
                    }
                }
                named
            })
            .collect();
    };
    weak::follow(par, objects, &definitions, imports, (&named, &mut targets));
    drop(definitions);
    phase("pe-icf-relocations");

    // Each associative section a foldable parent carries, and each unwind row
    // of a foldable function associated with another one, found in parallel
    // over every section of every object (serially, most of this function's
    // 100 ms on Chromium's link thread). An owner is of the same object, so
    // sorting each object's by owner, in input order for each, sorts them all.
    let found: Vec<Vec<(u32, Target<'a>)>> = par
        .iter(roles)
        .enumerate()
        .map(|(oi, object_roles)| {
            let (foldable, ids, section_target) = (&foldable, &*ids, &section_target);
            // Most sections of a C++ object are copies that lost.
            let live = kept[oi].iter().zip(object_roles).enumerate().filter(|(_, (kept, _))| **kept);
            let found = live.flat_map(move |(si, (_, role))| {
                let object = &objects[oi];
                let owners = match role {
                    Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => {
                        let parent = parent.index();
                        let name = object.section_name_at(si);
                        let described = (name == b".pdata").then(|| described_function(object, si)).flatten();
                        let ignored = matches!(name, b".gfids$y" | b".giats$y" | b".gljmp$y");
                        [(!ignored).then_some(parent), described.filter(|&function| function != parent)]
                    }
                    _ => [None, None],
                };
                owners.into_iter().flatten().filter_map(move |owner| {
                    let owner = ids[oi][owner].get()?;
                    if !foldable(owner as usize) || object.is_droppable_section(si) {
                        return None;
                    }
                    Some((owner, section_target(InputSectionRef::from_indices_unchecked(oi, si), 0)))
                })
            });
            let mut found: Vec<_> = found.collect();
            found.sort_by_key(|&(owner, _)| owner);
            found
        })
        .collect();
    *children = bald_parallel_write::par_flatten(par, found);
    attach_children(par, nodes, children);
    phase("pe-icf-targets");
    targets
}
