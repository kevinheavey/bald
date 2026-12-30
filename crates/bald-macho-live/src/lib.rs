mod graph;
pub mod roots;
use bald_macho_ids::AtomId;
use bald_macho_input::MachoObject;
use bald_macho_live_state::{LiveSections, index::names as index_names};
use bald_macho_names::{NameTable, ObjectNames};
use bald_macho_unwind_graph as unwind;
use bald_ragged_table::RaggedTable;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
pub fn compute(
    par: &bald_par::Par,
    objects: &[MachoObject],
    root_candidates: &[&[u8]],
    keep_all_globals: bool,
) -> LiveSections {
    let (names, object_names) = index_names(objects);
    let edges = unwind_edges(par, objects);
    compute_with_edges(par, objects, root_candidates, keep_all_globals, (&names, &object_names), edges)
}

/// The unwind-table edges liveness adds to relocations: each function keeps
/// its LSDA. They need no names, so a caller may build them early.
pub struct UnwindEdges {
    local: RaggedTable<Vec<AtomId>>,
    named: unwind::NamedEdges,
}
impl UnwindEdges {
    /// A reference to a coalesced local label retains the selected weak body.
    pub fn add_representatives(&mut self, representatives: &[(AtomId, AtomId)]) {
        for &(atom, target) in representatives {
            if let Some(row) = self.local.get_mut(atom.object().index())
                && let Some(edges) = row.get_mut(atom.section().index())
            {
                edges.push(target);
            }
        }
    }
}
/// Build `UnwindEdges` for the objects' current (split) atoms.
pub fn unwind_edges(par: &bald_par::Par, objects: &[MachoObject]) -> UnwindEdges {
    graph::unwind_edges(par, objects)
}
/// `compute_with_names`, with `edges` from `unwind_edges` of these objects.
pub fn compute_with_edges(
    par: &bald_par::Par,
    objects: &[MachoObject],
    root_candidates: &[&[u8]],
    keep_all_globals: bool,
    (names, object_names): (&NameTable, &ObjectNames),
    edges: UnwindEdges,
) -> LiveSections {
    compute_rooted(
        par,
        objects,
        root_candidates,
        roots::Globals { all: keep_all_globals, exported: None, auto_hidden: false },
        (names, object_names),
        edges,
        false,
        &[],
    )
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn compute_rooted(
    par: &bald_par::Par,
    objects: &[MachoObject],
    root_candidates: &[&[u8]],
    globals: roots::Globals<'_>,
    (names, object_names): (&NameTable, &ObjectNames),
    edges: UnwindEdges,
    record_parents: bool,
    aliases: &[(String, String)],
) -> LiveSections {
    let candidates;
    let root_candidates = if aliases.is_empty() {
        root_candidates
    } else {
        candidates = root_candidates
            .iter()
            .copied()
            .chain(
                aliases
                    .iter()
                    .filter(|(_, alias)| {
                        globals.all || globals.exported.is_some_and(|exported| exported(alias.as_bytes()))
                    })
                    .map(|(_, alias)| alias.as_bytes()),
            )
            .collect::<Vec<_>>();
        candidates.as_slice()
    };
    let mut definitions = bald_macho_live_definitions::definitions(par, objects, object_names, names);
    definitions.add_aliases(aliases, names);
    bald_macho_live_definitions::add_objc_dispatcher(&mut definitions, objects, object_names, names);
    let (mut roots, commons, private_common) =
        roots::collect(par, objects, root_candidates, globals, &definitions, names, object_names);
    let taken = not_taken(names.len());
    for name in commons {
        // A tentative public definition can have a hidden section override.
        // Marking the name taken must also enqueue that selected definition.
        if let Some(atoms) = definitions.get(name) {
            roots.extend_from_slice(atoms);
        }
        taken[name.index()].store(true, Ordering::Relaxed);
    }
    for candidate in root_candidates {
        if let Some(name) = names.find(candidate) {
            taken[name.index()].store(true, Ordering::Relaxed);
        }
    }
    let mut live = reachable(
        par,
        objects,
        object_names,
        &graph::Taken { definitions: &definitions, taken: Some(&taken) },
        &edges,
        roots,
        record_parents,
    );
    live.names = (!globals.all || private_common).then(|| {
        let mut referenced: Vec<bool> = taken.iter().map(|taken| taken.load(Ordering::Relaxed)).collect();
        // A synthesized selector call demands the dispatcher alias as well as
        // its atom. Otherwise export filtering drops the alias after GC.
        if aliases.iter().any(|(_, alias)| alias == "_objc_msgSend")
            && let Some(dispatcher) = names.find(b"_objc_msgSend")
            && objects.iter().enumerate().any(|(oi, object)| {
                object.symbols.iter().enumerate().any(|(si, symbol)| {
                    if !symbol.is_undef() || symbol.is_stab() || !object.sym_name(symbol).starts_with(b"_objc_msgSend$")
                    {
                        return false;
                    }
                    let name = object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(oi, si));
                    referenced[name.index()] && definitions.get(name) == definitions.get(dispatcher)
                })
            })
        {
            referenced[dispatcher.index()] = true;
        }
        // Commons have no atom. Preserve their canonical names, and every
        // intermediate alias, when anything live refers to an alias chain.
        let aliases = bald_macho_aliases::known(aliases, names);
        loop {
            let mut changed = false;
            for (real, alias) in aliases.iter().rev() {
                if referenced[alias.index()] && !referenced[real.index()] {
                    referenced[real.index()] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        referenced
    });
    live
}
fn not_taken(names: usize) -> Vec<AtomicBool> {
    (0..names).map(|_| AtomicBool::new(false)).collect()
}

/// Reachability for a localized patch: use the current root and edge rules,
/// with resolution's selected definitions and the image's retained roots.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn compute_selected(
    par: &bald_par::Par,
    objects: &[MachoObject],
    names: &NameTable,
    object_names: &ObjectNames,
    selected: Vec<Option<(AtomId, bool)>>,
    retained_roots: Vec<AtomId>,
    keep_all_globals: bool,
    external_live: impl Fn(bald_macho_names::NameId) -> bool,
) -> LiveSections {
    // The patch already resolved original object order and weak winners.
    // Take its table directly instead of scanning and allocating it again.
    let definitions = bald_macho_live_definitions::Definitions::from_selected(selected);
    let (mut roots, _, _) = roots::collect(
        par,
        objects,
        &[],
        roots::Globals { all: keep_all_globals, exported: None, auto_hidden: false },
        &definitions,
        names,
        object_names,
    );
    roots.extend(retained_roots);
    // A localized link has no atom for an unchanged external definition.
    // Such an edge still activates a live_support contribution.
    for atom in roots::live_support(par, objects) {
        if objects[atom.object().index()].sections[atom.section().index()].relocs.iter().any(|r| {
            r.is_extern()
                && objects[atom.object().index()].symbols.get(r.symbolnum() as usize).is_some()
                && external_live(object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(
                    atom.object().index(),
                    r.symbolnum() as usize,
                )))
        }) {
            roots.push(atom);
        }
    }
    let taken = not_taken(names.len());
    reachable(
        par,
        objects,
        object_names,
        &graph::Taken { definitions: &definitions, taken: Some(&taken) },
        &graph::unwind_edges(par, objects),
        roots,
        false,
    )
}
/// Published by the worker that first claimed the child. The traversal
/// joins the workers before reading any parent.
#[repr(transparent)]
struct Parent(AtomicU64);
impl Parent {
    fn unseen() -> Self {
        Self(AtomicU64::new(u64::MAX))
    }

    #[inline]
    fn record(&self, atom: AtomId) {
        let packed = (atom.object().index() as u64) << 32 | atom.section().index() as u64;
        self.0.store(packed, Ordering::Relaxed);
    }

    #[inline]
    fn get(&self) -> Option<AtomId> {
        let packed = self.0.load(Ordering::Relaxed);
        (packed != u64::MAX).then(|| AtomId::from_indices_unchecked((packed >> 32) as usize, packed as u32 as usize))
    }
}

#[test]
fn parent_preserves_both_coordinates_and_absence() {
    assert_eq!(size_of::<Parent>(), size_of::<u64>());
    let parent = Parent::unseen();
    assert_eq!(parent.get(), None);
    for atom in [AtomId::from_indices_unchecked(0, 0), AtomId::from_indices_unchecked(45, 123)] {
        std::thread::scope(|scope| {
            scope.spawn(|| parent.record(atom));
        });
        assert_eq!(parent.get(), Some(atom));
    }
}

/// Each task owns a stack of already claimed atoms. Split wide stacks
/// in half for other workers to steal. A narrow chain reuses both buffers
/// without spawning tasks or waiting for other chains to reach its depth.
fn drain<'scope>(
    scope: bald_par::Scope<'_, 'scope>,
    mut stack: Vec<AtomId>,
    expand: &'scope (impl Fn(AtomId, &mut Vec<AtomId>) + Sync),
    prefetch: &'scope (impl Fn(AtomId, bool) + Sync),
) {
    const BATCH: usize = 64;
    let parallel = rayon::current_num_threads() > 1;
    let mut dependencies = Vec::new();
    loop {
        while parallel && stack.len() >= 2 * BATCH {
            let half = stack.split_off(stack.len() / 2);
            scope.spawn(move |_, scope| drain(scope, half, expand, prefetch));
        }
        let Some(atom) = stack.pop() else { return };
        // Of the atoms next in turn, bring in one's section, and the
        // relocations of one whose section was.
        for (at, relocations) in [(4, false), (2, true)] {
            if let Some(next) = stack.len().checked_sub(at) {
                prefetch(stack[next], relocations);
            }
        }
        dependencies.clear();
        expand(atom, &mut dependencies);
        stack.extend_from_slice(&dependencies);
    }
}

/// Atoms and names are claimed once, in any order. Finish each walk
/// before probing live_support sections against the resulting live set.
fn reachable(
    par: &bald_par::Par,
    objects: &[MachoObject],
    object_names: &ObjectNames,
    definitions: &graph::Taken<'_>,
    edges: &UnwindEdges,
    roots: Vec<AtomId>,
    record_parents: bool,
) -> LiveSections {
    use rayon::prelude::*;
    let named = &edges.named;
    let edges = &edges.local;
    let mut starts = Vec::with_capacity(edges.row_count() + 1);
    let mut atoms = 0;
    for row in edges.iter() {
        starts.push(atoms);
        atoms += row.len();
    }
    let marks: Vec<AtomicBool> = (0..atoms).map(|_| AtomicBool::new(false)).collect();
    let parents: Vec<Parent> = (0..if record_parents { atoms } else { 0 }).map(|_| Parent::unseen()).collect();
    // Most references are to atoms already claimed; reading first leaves
    // their cache lines shared instead of pulling them to every core.
    let claim = |atom: &AtomId| {
        let mark = &marks[starts[atom.object().index()] + atom.section().index()];
        !mark.load(Ordering::Relaxed) && !mark.swap(true, Ordering::Relaxed)
    };
    let lookups: Vec<_> = objects.iter().map(bald_macho_atom_lookup::AtomLookup::new).collect();
    let expand = |atom: AtomId, dependencies: &mut Vec<AtomId>| {
        dependencies.extend_from_slice(&edges[atom.object().index()][atom.section().index()]);
        graph::add_dependencies(&lookups, atom, definitions, object_names, dependencies);
        named.visit(atom, |reloc| {
            graph::add_named_target(
                &objects[atom.object().index()],
                atom.object(),
                definitions,
                object_names,
                reloc,
                dependencies,
            );
        });
        dependencies.retain(&claim);
    };
    let prefetch = |atom: AtomId, relocations: bool| {
        let section = &objects[atom.object().index()].sections[atom.section().index()];
        if !relocations {
            bald_parallel_write::prefetch_read(section);
        } else if let Some(first) = section.relocs.first() {
            bald_parallel_write::prefetch_read(first);
        }
    };
    let mut frontier: Vec<AtomId> = roots.into_iter().filter(|root| claim(root)).collect();
    // A live_support atom lives only once it refers to something live, as
    // ld64 decides: retry the unreached ones until none joins.
    let mut support = roots::live_support(par, objects);
    let probe = graph::Taken { definitions: definitions.definitions, taken: None };
    let is_marked =
        |atom: &AtomId| marks[starts[atom.object().index()] + atom.section().index()].load(Ordering::Relaxed);
    let support_references = |atom: AtomId| {
        let mut references = edges[atom.object().index()][atom.section().index()].clone();
        graph::add_dependencies(&lookups, atom, &probe, object_names, &mut references);
        references
    };
    // A reference to a name no object defines (a dylib's) has no atom: it
    // is live once something live refers to the name too.
    let support_imports: FxHashSet<_> =
        support.iter().flat_map(|atom| undefined_references(objects, object_names, *atom)).collect();
    // Preserve breadth-first paths for -why_live. On ordinary links
    // only the closure matters, so workers can proceed independently.
    let visit = |&atom: &AtomId| {
        let mut dependencies = Vec::new();
        expand(atom, &mut dependencies);
        for dependency in &dependencies {
            let at = starts[dependency.object().index()] + dependency.section().index();
            parents[at].record(atom);
        }
        dependencies
    };
    let level = |frontier: &[AtomId]| -> Vec<AtomId> {
        if frontier.len() < 64 {
            frontier.iter().flat_map(visit).collect()
        } else {
            par.iter(frontier).flat_map_iter(visit).collect()
        }
    };
    for round in 0.. {
        if record_parents {
            while !frontier.is_empty() {
                frontier = level(&frontier);
            }
        } else if !frontier.is_empty() {
            par.scope(|_, scope| drain(scope, frontier, &expand, &prefetch));
        }
        support.retain(|atom| !is_marked(atom));
        let live_imports: FxHashSet<_> = if support.is_empty() || support_imports.is_empty() {
            Default::default()
        } else {
            (par.iter(objects).enumerate())
                .flat_map_iter(|(object, row)| {
                    (0..row.sections.len())
                        .map(move |section| AtomId::from_indices_unchecked(object, section))
                        .filter(|atom| is_marked(atom))
                        .flat_map(|atom| undefined_references(objects, object_names, atom))
                        .filter(|name| support_imports.contains(name))
                        .collect::<Vec<_>>()
                })
                .collect()
        };
        frontier = (support.iter())
            .filter(|atom| {
                support_references(**atom).iter().any(is_marked)
                    || (!live_imports.is_empty()
                        && undefined_references(objects, object_names, **atom).any(|name| live_imports.contains(&name)))
            })
            .copied()
            .collect();
        if frontier.is_empty() {
            break;
        }
        frontier.retain(|atom| claim(atom));
        // Support atoms that wait on each other join one per round: past a
        // few rounds, let each newly live atom wake those that refer to it.
        if round == 2 {
            let mut waiting: FxHashMap<Result<AtomId, bald_macho_names::NameId>, Vec<usize>> = FxHashMap::default();
            let names = |atom| undefined_references(objects, object_names, atom).map(Err);
            for (at, &atom) in support.iter().enumerate().filter(|(_, atom)| !is_marked(atom)) {
                for reference in support_references(atom).into_iter().map(Ok).chain(names(atom)) {
                    waiting.entry(reference).or_default().push(at);
                }
            }
            let mut wake = |atom, woken: &mut Vec<usize>| {
                for live in std::iter::once(Ok(atom)).chain(names(atom)) {
                    woken.extend(waiting.remove(&live).into_iter().flatten());
                }
            };
            // The rounds decide each atom's parent: whatever the live atoms
            // reach comes first, then those that wait on any of it, in order.
            while record_parents && !frontier.is_empty() {
                let mut woken = Vec::new();
                while !frontier.is_empty() {
                    frontier.iter().for_each(|&atom| wake(atom, &mut woken));
                    frontier = level(&frontier);
                }
                woken.sort_unstable();
                frontier = woken.into_iter().map(|at| support[at]).filter(&claim).collect();
            }
            let (mut dependencies, mut woken) = (Vec::new(), Vec::new());
            while let Some(atom) = frontier.pop() {
                wake(atom, &mut woken);
                frontier.extend(woken.drain(..).map(|at| support[at]).filter(&claim));
                dependencies.clear();
                expand(atom, &mut dependencies);
                frontier.append(&mut dependencies);
            }
            break;
        }
    }
    LiveSections {
        sections: RaggedTable::from_entries(
            edges.iter().map(|row| row.len()),
            par.into_iter(marks).with_min_len(1 << 14).map(AtomicBool::into_inner).collect(),
        ),
        names: None,
        parents: record_parents.then(|| {
            RaggedTable::from_fn(edges.iter().map(|row| row.len()), |object, section| {
                parents[starts[object] + section].get()
            })
        }),
    }
}

/// The names `atom` refers to through symbols its object leaves undefined.
fn undefined_references<'a>(
    objects: &'a [MachoObject],
    object_names: &'a ObjectNames,
    atom: AtomId,
) -> impl Iterator<Item = bald_macho_names::NameId> + 'a {
    let object = &objects[atom.object().index()];
    (object.sections[atom.section().index()].relocs.iter())
        .filter(|reloc| reloc.is_extern())
        .filter(move |reloc| {
            object.symbols.get(reloc.symbolnum() as usize).is_some_and(|symbol| symbol.n_type & 0x0e == 0)
        })
        .map(move |reloc| {
            object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(
                atom.object().index(),
                reloc.symbolnum() as usize,
            ))
        })
}
