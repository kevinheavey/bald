//! Whether a patch keeps every archive member a full link would load: the
//! proof `slow` makes from every input's symbol table, made first from
//! what the image's state and patch snapshot already hold.
//!
//! The state resolves each object's references to globals and imports, and
//! names each global's definer; the snapshot holds the hashes of the names
//! each member the link left out defines. Only the changed objects are
//! read. rust-analyzer's proof read 3,000 archives' members and a million
//! references in 38 ms; this reads the changed objects and walks indices.
//!
//! It proves less than `slow` can, never more: where it cannot, `slow`
//! decides. A name a member the link left out defines, if referred to,
//! fails both (that member might load first); a name two units define
//! (weak copies, commons) gives `slow` no edge, and here weak copies fail
//! and a common is a global with no definer. A common in one object and a
//! definition in a member is the one edge this follows and `slow` does
//! not: ld64 loads a member over a common when its definition is data
//! (`bald-macho-archive-tentative`), so the edge is a demand there.
use bald_failure::Failure;
use bald_input_fingerprint::probe_hash;
use bald_macho_incr_state::{GlobalState, StateView};
use bald_macho_patch_snapshot::Snapshot;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub mod contested;
pub mod order;
pub mod slow;

/// An object the patch changed or added, by its state index.
pub struct Unit<'a> {
    pub index: usize,
    pub name: &'a str,
    pub data: &'a [u8],
}

/// A changed archive's members now, by the archive's cached path.
pub struct Archive<'a> {
    pub path: &'a str,
    pub members: Vec<Member<'a>>,
}

pub struct Member<'a> {
    pub name: &'a str,
    /// What it defines, by `probe_hash`, if the link left it out.
    pub providers: &'a [u64],
    pub autolink: bool,
}

/// Every member that loaded still loads from the link's roots, and each
/// changed one does: `gone` objects need not load.
pub fn retained(
    par: &bald_par::Par,
    state: &StateView<'_>,
    inputs: slow::Inputs<'_, '_>,
    archives: &[Archive<'_>],
    required: &[&str],
    gone: &[usize],
    changed: &[Unit<'_>],
) -> Result<(), Failure> {
    // Renamed objects keep their indices, and members their shape: a
    // renamed archive only leaves its linked new members' names unmatched,
    // so their definitions count as left out.
    let snapshot = inputs.1;
    fast(par, state, snapshot, archives, required, gone, changed)
        .or_else(|_| slow::retained(par, state, inputs, required, gone, changed))
}

/// Where a reference leads: no unit that certainly loads, the one unit
/// defining it, or a failed proof.
#[derive(Clone, Copy)]
enum Edge {
    None,
    To(usize),
    Fail,
}

fn fast(
    par: &bald_par::Par,
    state: &StateView<'_>,
    snapshot: &Snapshot,
    archives: &[Archive<'_>],
    required: &[&str],
    gone: &[usize],
    changed: &[Unit<'_>],
) -> Result<(), Failure> {
    if (par.into_iter(0..state.global_count()))
        .any(|index| state.global_at(index).flags & GlobalState::WEAK != 0 && state.weak_copy_counts(index).0 > 1)
    {
        return Err(Failure::Unproven);
    }
    let count = (changed.iter().map(|unit| unit.index + 1)).fold(state.object_count(), usize::max);
    let mut slot = vec![None; count];
    for (at, unit) in changed.iter().enumerate() {
        slot[unit.index] = Some(at);
    }
    let mut is_gone = vec![false; count];
    for &index in gone {
        *is_gone.get_mut(index).ok_or(Failure::Unproven)? = true;
    }
    let name = |index: usize| slot[index].map_or_else(|| state.object_name(index), |at| changed[at].name);
    let retained = |index: usize| slot[index].is_some() || (!is_gone[index] && !state.object_name(index).is_empty());
    let member = |name: &str| name.ends_with(')') && name.contains('(');
    let scans: Vec<_> = (par.iter(changed))
        .map(|unit| bald_macho_archive_scan::scan_archive_symbols(unit.name, unit.data).ok().flatten())
        .collect::<Option<_>>()
        .ok_or(Failure::Unproven)?;
    // What the changed units define now: the first definer, and how many.
    let mut defined: FxHashMap<&[u8], (usize, u32)> = FxHashMap::default();
    for (unit, scan) in changed.iter().zip(&scans) {
        for &name in &scan.defined {
            defined.entry(name.bytes()).and_modify(|(_, count)| *count += 1).or_insert((unit.index, 1));
        }
    }
    let unselected = unselected(snapshot, archives, changed).ok_or(Failure::Unproven)?;
    let left_out = |name: &[u8]| unselected.contains(&probe_hash(name));
    // A name's one definer that loads, among the unchanged units the state
    // names and the changed ones as they are now.
    let resolve = |name: &[u8], definer: Option<usize>| {
        let kept = definer.filter(|&d| d < count && slot[d].is_none() && retained(d));
        let (first, now) = defined.get(name).map_or((None, 0), |&(first, now)| (Some(first), now));
        match (kept, now) {
            (Some(d), 0) => Edge::To(d),
            (None, 1) => first.map_or(Edge::None, Edge::To),
            _ => Edge::None,
        }
    };
    let globals: Vec<Edge> = (par.into_iter(0..state.global_count()))
        .map(|index| {
            let global = state.global_at(index);
            let name = global.name.as_bytes();
            if left_out(name) {
                Edge::Fail
            } else if global.flags & (GlobalState::COMMON | GlobalState::SUPPLIED) != 0
                || contested::contested(state, index)
            {
                // Which unchanged units declare a common is not recorded: a
                // loose one that does needs no member for it, and nor does a
                // reference a library met first. A copy that lost may
                // likewise be what a reference loads.
                Edge::None
            } else {
                resolve(name, global.definer.map(|d| d.index()))
            }
        })
        .collect();
    let imports: Vec<_> = state.imports().collect();
    let imports: Vec<bool> = par.iter(&imports).map(|import| left_out(import.name.as_bytes())).collect();
    let by_name = |name: &[u8]| {
        if left_out(name) {
            return Edge::Fail;
        }
        if let Some(index) = state.global_index_bytes(name) {
            return globals[index];
        }
        // A library supplies a name the image imports, whatever defines it now.
        let imported = std::str::from_utf8(name).is_ok_and(|name| state.import(name).is_some());
        if imported { Edge::None } else { resolve(name, None) }
    };
    // Each changed unit's, over all of them: one unit can hold most.
    let undefined: Vec<(usize, &[u8])> = (scans.iter().enumerate())
        .flat_map(|(at, scan)| scan.undefined.iter().map(move |name| (at, name.bytes())))
        .collect();
    let led: Vec<Edge> = par.iter(&undefined).map(|&(_, name)| by_name(name)).collect();
    let mut demands: Vec<Vec<Edge>> = vec![Vec::new(); scans.len()];
    for ((at, _), edge) in undefined.into_iter().zip(led) {
        demands[at].push(edge);
    }
    let edges: Vec<Vec<usize>> = (par.into_iter(0..count))
        .map(|index| {
            let mut edges = Vec::new();
            let mut follow = |edge| {
                match edge {
                    Edge::Fail => return None,
                    Edge::To(to) => edges.push(to),
                    Edge::None => {}
                }
                Some(())
            };
            if !retained(index) {
            } else if let Some(at) = slot[index] {
                for &edge in &demands[at] {
                    follow(edge)?;
                }
            } else {
                for global in state.refs(index) {
                    follow(*globals.get(global)?)?;
                }
                if state.import_refs(index).any(|import| imports.get(import).is_none_or(|&out| out)) {
                    return None;
                }
            }
            Some(edges)
        })
        .collect::<Option<_>>()
        .ok_or(Failure::Unproven)?;
    let mut queue: Vec<usize> = (0..count).filter(|&index| retained(index) && !member(name(index))).collect();
    for name in required {
        match by_name(name.as_bytes()) {
            Edge::Fail => return Err(Failure::Unproven),
            Edge::To(index) => queue.push(index),
            Edge::None => {}
        }
    }
    let mut reached = vec![false; count];
    while let Some(index) = queue.pop() {
        if !std::mem::replace(&mut reached[index], true) {
            queue.extend_from_slice(&edges[index]);
        }
    }
    (0..count).all(|index| reached[index] || !retained(index)).then_some(()).ok_or(Failure::Unproven)
}

/// The hashes of the names that members the link leaves out define;
/// `None` where a member has autolink commands, which `slow` reads as a
/// failure too, or an archive two members of one name. A gone member is no
/// longer in its archive (`changed_objects`), so it defines nothing.
fn unselected(snapshot: &Snapshot, archives: &[Archive<'_>], changed: &[Unit<'_>]) -> Option<FxHashSet<u64>> {
    let rewritten: FxHashSet<&str> = archives.iter().map(|archive| archive.path).collect();
    let linked: FxHashSet<&str> = changed.iter().map(|unit| unit.name).collect();
    let mut unselected = FxHashSet::default();
    let mut names = FxHashSet::default();
    for file in snapshot.files.iter().filter(|file| !rewritten.contains(file.path.as_str())) {
        names.clear();
        for member in &file.members {
            if member.loading.autolink || !names.insert(member.name.as_str()) {
                return None;
            }
            unselected.extend(member.providers.as_slice());
        }
    }
    for archive in archives {
        names.clear();
        for member in &archive.members {
            if member.autolink || !names.insert(member.name) {
                return None;
            }
            if !linked.contains(format!("{}({})", archive.path, member.name).as_str()) {
                unselected.extend(member.providers);
            }
        }
    }
    Some(unselected)
}
