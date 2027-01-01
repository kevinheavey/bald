//! Edits that may stop selecting an already linked archive member.

use crate::{ArchiveMember, Changed};
use bald_failure::Failure;
use bald_id::NonMaxU32;
use bald_macho_incr_retention::contested;
use bald_macho_incr_retention::{Archive, Member, Unit, slow::Inputs};
use bald_macho_incr_state::{GlobalState, StateView};
use bald_macho_input::MachoObject;
use rustc_hash::FxHashSet;

/// Refuse new demands an unselected member may meet. Then preserve the
/// ordinary patch path when no demand disappears. Otherwise,
/// try a rooted reachability proof before paying for a full replan. With
/// `candidates`, members an archive gained, that proof may have to wait
/// for the members the patch links (`Ok(true)`: call [`retained`] then).
#[expect(clippy::too_many_arguments)]
pub fn check(
    par: &bald_par::Par,
    state: &StateView<'_>,
    changed: &[Changed],
    parsed: &[MachoObject<'_>],
    removed: &[usize],
    (inputs, archives): (Inputs<'_, '_>, &[(String, Vec<ArchiveMember>)]),
    required: &[&str],
    candidates: bool,
) -> Result<bool, String> {
    let demands = globals(par, state, parsed, bald_macho_types::Nlist64::is_undef);
    let mut defines = globals(par, state, parsed, |symbol| !symbol.is_undef());
    defines.iter_mut().for_each(|globals| globals.sort_unstable());
    let member_copies = std::cell::LazyCell::new(|| contested::member_copies(state));
    let now: Vec<_> = changed.iter().zip(&defines).map(|(changed, now)| (changed.index, now.as_slice())).collect();
    let moved = contested::moved(state, &now, removed, |global| member_copies.contains(&global))?;
    crate::check_new_references(state, inputs.1, archives, changed, &demands, &moved)?;
    let held = |global: usize| contested::contested(state, global) && member_copies.contains(&global);
    let result = unchanged(state, changed, parsed, removed, inputs.2.churn.is_some(), held);
    // A new weak definition could make the old winning-copy proof stale.
    let weak = parsed.iter().any(|object| object.symbols.iter().any(|s| s.is_ext() && s.is_weak_def()));
    if result.is_err()
        && !weak
        && possibly_retained(state, changed, &demands, removed, required)
        && prove(par, state, (inputs, archives), required, removed, changed).is_ok()
    {
        return Ok(false);
    }
    result.map(|()| false).or_else(|error| if candidates && !weak { Ok(true) } else { Err(error) })
}

/// The recorded globals among each changed object's external symbols that
/// are `wanted`, looked up at once: rustc's units name tens of thousands.
fn globals(
    par: &bald_par::Par,
    state: &StateView<'_>,
    parsed: &[MachoObject<'_>],
    wanted: impl Fn(&bald_macho_types::Nlist64) -> bool + Copy,
) -> Vec<Vec<usize>> {
    use rayon::prelude::*;
    let names: Vec<(usize, &[u8])> = (parsed.iter().enumerate())
        .flat_map(|(index, object)| {
            (object.symbols.iter())
                .filter(move |symbol| !symbol.is_stab() && symbol.is_ext() && wanted(symbol))
                .map(move |symbol| (index, object.sym_name(symbol)))
        })
        .collect();
    let found: Vec<Option<usize>> = par.iter(&names).map(|(_, name)| state.global_index_bytes(name)).collect();
    let mut demands = vec![Vec::new(); parsed.len()];
    for ((index, _), global) in names.into_iter().zip(found) {
        demands[index].extend(global);
    }
    demands
}

/// Once a patch has every object it links, as they are now: members load in
/// the order they did where that shows. With `reachability`, for a patch
/// that links gained members, every member it keeps still loads from the
/// link's roots, and so does each it links.
pub fn settled(
    par: &bald_par::Par,
    state: &StateView<'_>,
    inputs: (Inputs<'_, '_>, &[(String, Vec<ArchiveMember>)]),
    required: &[&str],
    removed: &[usize],
    (changed, objects, reachability): (&[Changed], &[MachoObject<'_>], bool),
) -> Result<(), String> {
    let now: Vec<_> = changed.iter().map(|changed| changed.index).zip(objects).collect();
    if let Some(name) = bald_macho_incr_retention::order::moved(state, &inputs.0.1.files, &now, removed) {
        return Err(format!("archive members may load in another order: a reference to {name} moved"));
    }
    let offers = inputs
        .1
        .iter()
        .map(|(path, now)| (path.as_str(), now.iter().map(|m| (m.name.as_str(), m.providers.as_slice())).collect()));
    if let Some(name) = contested::asked_anew(state, inputs.0.1, offers) {
        return Err(format!("another archive member is the first to define {name}, a common"));
    }
    if reachability { retained(par, state, inputs, required, removed, changed) } else { Ok(()) }
}

fn retained(
    par: &bald_par::Par,
    state: &StateView<'_>,
    inputs: (Inputs<'_, '_>, &[(String, Vec<ArchiveMember>)]),
    required: &[&str],
    removed: &[usize],
    changed: &[Changed],
) -> Result<(), String> {
    (prove(par, state, inputs, required, removed, changed))
        .map_err(|_| "an archive demand disappeared; selection must be replanned".into())
}

fn prove(
    par: &bald_par::Par,
    state: &StateView<'_>,
    (inputs, archives): (Inputs<'_, '_>, &[(String, Vec<ArchiveMember>)]),
    required: &[&str],
    gone: &[usize],
    changed: &[Changed],
) -> Result<(), Failure> {
    let archives: Vec<Archive<'_>> = (archives.iter())
        .map(|(path, members)| Archive {
            path,
            members: (members.iter())
                .map(|m| Member { name: &m.name, providers: m.providers.as_slice(), autolink: m.loading.autolink })
                .collect(),
        })
        .collect();
    let units: Vec<Unit<'_>> =
        changed.iter().map(|object| Unit { index: object.index, name: &object.name, data: object.data }).collect();
    bald_macho_incr_retention::retained(par, state, inputs, &archives, required, gone, &units)
}

fn unchanged(
    state: &StateView<'_>,
    changed: &[Changed],
    parsed: &[MachoObject<'_>],
    removed: &[usize],
    churn: bool,
    held: impl Fn(usize) -> bool,
) -> Result<(), String> {
    // Recorded archive objects use archive(member) names. A loose path with
    // that shape is conservatively replanned too; renames retain the shape.
    let member = |index: usize| {
        let name = state.object_name(index);
        name.ends_with(')') && name.contains('(')
    };
    // A removed member's code is freed like any removed object's, and the
    // check below covers what it demanded, so losing a demand on it is no
    // selection change.
    let common_member =
        std::cell::LazyCell::new(|| (0..state.object_count()).any(|i| state.object_commons(i) != 0 && member(i)));
    let archive_demand = |object: usize, global: usize| {
        // A member's copy that lost may be what loaded for it.
        if held(global) {
            return true;
        }
        let global = state.global_at(global);
        // Which objects declare a common is not recorded: any member with
        // one may have loaded for it.
        if global.flags & GlobalState::COMMON != 0 {
            return *common_member;
        }
        // A linker-made definition has no definer to demand.
        global.definer.is_some_and(|definer| {
            let definer = definer.index();
            definer < state.object_count() && definer != object && member(definer) && !removed.contains(&definer)
        })
    };
    // As rustc moves items between codegen units, the demands of the units
    // it rewrote or dropped may move to others: one may go only if a loose
    // object still makes it (an archive member's demand might be a cycle's).
    let mut lost: FxHashSet<usize> = FxHashSet::default();
    if churn {
        let dropped = (changed.iter().map(|changed| changed.index).filter(|&index| index < state.object_count()))
            .chain(removed.iter().copied())
            .flat_map(|object| state.refs(object).filter(move |&global| archive_demand(object, global)));
        lost.extend(dropped);
        let made: FxHashSet<&[u8]> = (changed.iter().zip(parsed))
            .filter(|(changed, _)| changed.index >= state.object_count() || !member(changed.index))
            .flat_map(|(_, object)| {
                (object.symbols.iter())
                    .filter(|symbol| !symbol.is_stab() && symbol.is_ext() && (symbol.is_undef() || symbol.is_common()))
                    .map(|symbol| object.sym_name(symbol))
            })
            .collect();
        lost.retain(|&global| !made.contains(state.global_at(global).name.as_bytes()));
        let replaced: FxHashSet<usize> =
            changed.iter().map(|changed| changed.index).chain(removed.iter().copied()).collect();
        for object in (0..state.object_count()).filter(|&index| !member(index) && !replaced.contains(&index)) {
            if lost.is_empty() {
                break;
            }
            for global in state.refs(object) {
                lost.remove(&global);
            }
        }
        if !lost.is_empty() {
            return Err("an archive demand disappeared; selection must be replanned".into());
        }
    }
    for (changed, object) in changed.iter().zip(parsed) {
        if changed.index >= state.object_count() {
            continue;
        }
        // Under churn, demands were proved in aggregate above.
        let mut demands: FxHashSet<_> = state
            .refs(changed.index)
            .filter(|&global| !churn && archive_demand(changed.index, global))
            .map(|global| state.global_at(global).name.as_bytes())
            .collect();
        let mut definitions: FxHashSet<_> = if member(changed.index) {
            state.defines(changed.index).map(|global| state.global_at(global).name.as_bytes()).collect()
        } else {
            FxHashSet::default()
        };
        if demands.is_empty() && definitions.is_empty() {
            continue;
        }
        for symbol in &object.symbols {
            if symbol.is_stab() || !symbol.is_ext() {
                continue;
            }
            let name = object.sym_name(symbol);
            if symbol.is_undef() {
                // Weak Mach-O references still select archive definitions.
                demands.remove(name);
            } else {
                if symbol.is_common() {
                    demands.remove(name);
                }
                definitions.remove(name);
            }
        }
        if !demands.is_empty() {
            return Err("an archive demand disappeared; selection must be replanned".into());
        }
        if !definitions.is_empty() {
            return Err("a linked archive member dropped a definition; selection must be replanned".into());
        }
    }
    if !churn && removed.iter().any(|&object| state.refs(object).any(|global| archive_demand(object, global))) {
        return Err("a removed object demanded an archive member; selection must be replanned".into());
    }
    Ok(())
}

/// Reject an unrooted old closure before reading any unchanged symbol tables.
/// Old winners overestimate reachability when definitions change; only the
/// subsequent unique-provider proof can accept a patch. rustc replaces codegen
/// units on most edits: those `removed` hold and demand nothing now, and each
/// loose object `changed` adds past the recorded ones roots what it demands.
fn possibly_retained(
    state: &StateView<'_>,
    changed: &[Changed],
    demands: &[Vec<usize>],
    removed: &[usize],
    required: &[&str],
) -> bool {
    let edits: rustc_hash::FxHashMap<_, _> =
        changed.iter().zip(demands).map(|(changed, demands)| (changed.index, demands)).collect();
    // One that is gone counts as reached, and leads nowhere.
    let mut reached = vec![false; state.object_count()];
    for &index in removed {
        reached[index] = true;
    }
    let loose = |name: &str| !(name.ends_with(')') && name.contains('('));
    let mut queue: Vec<_> = (0..state.object_count()).filter(|&index| loose(state.object_name(index))).collect();
    for (_, demands) in
        changed.iter().zip(demands).filter(|(changed, _)| changed.index >= reached.len() && loose(&changed.name))
    {
        queue.extend(demands.iter().filter_map(|&global| state.global_at(global).definer.map(NonMaxU32::index)));
    }
    queue.extend(required.iter().filter_map(|name| state.global(name)?.definer.map(NonMaxU32::index)));
    while let Some(index) = queue.pop() {
        if index >= reached.len() || std::mem::replace(&mut reached[index], true) {
            continue;
        }
        let demand = |global| {
            if let Some(definer) = state.global_at(global).definer.map(NonMaxU32::index)
                && definer < reached.len()
                && !reached[definer]
            {
                queue.push(definer);
            }
        };
        if let Some(demands) = edits.get(&index) {
            demands.iter().copied().for_each(demand);
        } else {
            state.refs(index).for_each(demand);
        }
    }
    reached.into_iter().all(|reached| reached)
}
