mod graph;
mod walk;
use bald_macho_ids::AtomId;
use bald_macho_input::MachoObject;
use bald_macho_live_definitions::Definitions;
use bald_macho_live_roots as roots;
use bald_macho_live_state::{LiveSections, index::names as index_names};
use bald_macho_names::{NameTable, ObjectNames};
use bald_macho_unwind_graph as unwind;
use bald_ragged_table::RaggedTable;
use std::sync::atomic::{AtomicBool, Ordering};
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
    let mut live = reachable(par, objects, object_names, &definitions, &taken, &edges, roots, record_parents);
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
    let definitions = Definitions::from_selected(selected);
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
    reachable(par, objects, object_names, &definitions, &taken, &graph::unwind_edges(par, objects), roots, false)
}
/// The atoms that `roots` lead to, and the names in `names`, which gets all that a live atom refers to.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn reachable(
    par: &bald_par::Par,
    objects: &[MachoObject],
    object_names: &ObjectNames,
    definitions: &Definitions,
    names: &[AtomicBool],
    edges: &UnwindEdges,
    roots: Vec<AtomId>,
    record_parents: bool,
) -> LiveSections {
    use rayon::prelude::*;
    let lookups: Vec<_> = objects.iter().map(bald_macho_atom_lookup::AtomLookup::new).collect();
    let graph = graph::Graph { objects, lookups: &lookups, names: object_names, definitions, edges };
    let mut walk = walk::Walk::new(graph, names, record_parents);
    let frontier = roots.into_iter().filter(|&root| walk.reach(root)).collect();
    walk::settle(&mut walk::Running(par, &mut walk), frontier, roots::live_support(par, objects));
    let (marks, parents) = walk.finish();
    let lengths = || objects.iter().map(|object| object.sections.len());
    LiveSections {
        sections: RaggedTable::from_entries(
            lengths(),
            par.into_iter(marks).with_min_len(1 << 14).map(AtomicBool::into_inner).collect(),
        ),
        names: None,
        parents: parents.map(|parents| RaggedTable::from_entries(lengths(), parents)),
    }
}
