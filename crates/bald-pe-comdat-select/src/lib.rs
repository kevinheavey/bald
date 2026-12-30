//! COFF COMDAT leader selection: pick each group's winner under the LLD,
//! GNU ld or MSVC LINK rules, then resolve associative sections.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_comdat::{Comdat, LeaderSelection};
use bald_pe_names::names;
use bald_pe_write_types::InputSectionRef;

use anyhow::{Result, bail, ensure};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_STATIC, MsvcCodegen};
use bald_par::Par;
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
struct ComdatWinner {
    input: InputSectionRef,
    selection: LeaderSelection,
    autortfm: bool,
    mixed: bool,
}

/// Each object's leaders found by symbol, as (section, name ID), and the
/// link's name table, which gave the IDs.
#[derive(Clone, Copy)]
pub struct Leaders<'a> {
    pub ids: &'a [Vec<(u32, u32)>],
    pub names: &'a dyn bald_coff::SymbolNames,
}

/// The candidates of names whose every copy is `ANY`, where the first wins:
/// chosen by name ID, without hashing or comparing a name.
struct AnyWinners {
    /// Each name's first such candidate, counting sections across the link.
    first: Vec<AtomicU32>,
    /// Whether the name also has a candidate with another rule.
    mixed: Vec<AtomicBool>,
    /// How many sections precede each object's.
    before: Vec<u32>,
}
impl AnyWinners {
    fn new(par: &Par, count: usize, info: &[Vec<Option<Comdat>>]) -> Option<Self> {
        let mut total = 0u32;
        let mut before = Vec::with_capacity(info.len());
        for roles in info {
            before.push(total);
            total = total.checked_add(u32::try_from(roles.len()).ok()?).filter(|&total| total != u32::MAX)?;
        }
        Some(Self {
            first: par.into_iter(0..count).map(|_| AtomicU32::new(u32::MAX)).collect(),
            mixed: par.into_iter(0..count).map(|_| AtomicBool::new(false)).collect(),
            before,
        })
    }
}

const _: () = assert!(size_of::<LeaderSelection>() == 1 && size_of::<ComdatWinner>() == 12);

fn merge_comdat(
    previous: &mut ComdatWinner,
    mut candidate: ComdatWinner,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    mingw: bool,
    msvc_ltcg: bool,
) -> Result<()> {
    // ANY retains the first definition without inspecting either contribution.
    // Avoid chasing section metadata for the common duplicate-template case.
    if previous.selection == LeaderSelection::Any && candidate.selection == LeaderSelection::Any {
        return Ok(());
    }
    let object = &objects[candidate.input.object().index()];
    let section_index = candidate.input.section().index();
    let Some(Comdat::Leader { key, selection }) = info[candidate.input.object().index()][section_index] else {
        unreachable!()
    };
    let previous_object = previous.input.object().index();
    let previous_section = previous.input.section().index();
    let old = &objects[previous_object].sections[previous_section];
    let new = &object.sections[section_index];
    if msvc_ltcg {
        // LINK applies the incumbent's rule. A replacement keeps
        // its own rule for subsequent contributions.
        let replace = match (previous.selection, candidate.selection) {
            (LeaderSelection::Largest, _) => Some(new.size_of_raw_data > old.size_of_raw_data),
            (LeaderSelection::Any, LeaderSelection::Largest) => Some(true),
            (rule @ (LeaderSelection::SameSize | LeaderSelection::ExactMatch), next)
                if next == rule || next == LeaderSelection::Largest =>
            {
                // LINK compares the recorded COFF checksums for both rules.
                let Some(Comdat::Leader { selection: first, .. }) = info[previous_object][previous_section] else {
                    unreachable!()
                };
                ensure!(
                    first.checksum() == selection.checksum(),
                    "COMDAT `{}` has different checksums in {} and {}",
                    String::from_utf8_lossy(key.name(object)),
                    objects[previous_object].name,
                    object.name
                );
                Some(false)
            }
            _ => None,
        };
        if let Some(replace) = replace {
            if replace {
                *previous = candidate;
            }
            return Ok(());
        }
    }
    // MSVC uses ANY for /GR- vftables and LARGEST for /GR, and mixed RTTI
    // settings are valid. As in LLD, only a copy that wins this way keeps
    // the rule LARGEST: one that stays has its own for the next copy.
    let mut incumbent = previous.selection;
    if matches!(
        (incumbent, candidate.selection),
        (LeaderSelection::Any, LeaderSelection::Largest) | (LeaderSelection::Largest, LeaderSelection::Any)
    ) {
        incumbent = LeaderSelection::Largest;
        candidate.selection = LeaderSelection::Largest;
    }
    // GCC marks typeinfo SAME_SIZE where clang writes ANY. lld in MinGW mode
    // merges the two as SAME_SIZE, including the auxiliary-length fallback.
    if mingw
        && matches!(
            (incumbent, candidate.selection),
            (LeaderSelection::Any, LeaderSelection::SameSize) | (LeaderSelection::SameSize, LeaderSelection::Any)
        )
    {
        incumbent = LeaderSelection::SameSize;
        candidate.selection = LeaderSelection::SameSize;
    }
    if incumbent != candidate.selection {
        bail!(
            "conflicting COMDAT selection for `{}`: {} in {} and {} in {}",
            String::from_utf8_lossy(key.name(object)),
            incumbent as u8,
            objects[previous_object].name,
            candidate.selection as u8,
            object.name
        );
    }
    match candidate.selection {
        LeaderSelection::NoDuplicates => bail!(
            "duplicate COMDAT `{}` in {} and {}",
            String::from_utf8_lossy(key.name(object)),
            objects[previous_object].name,
            object.name
        ),
        // GNU keeps the first NEWEST. AutoRTFM preference is handled
        // separately, after all potential LARGEST promotions.
        LeaderSelection::Any | LeaderSelection::AutoRtfmAny | LeaderSelection::Newest => {}
        LeaderSelection::SameSize => {
            let auxiliary_length = |object: &CoffObject<'_>, section: usize| {
                object.symbols.iter().enumerate().find_map(|(i, symbol)| {
                    (symbol.storage_class == IMAGE_SYM_CLASS_STATIC
                        && symbol.section_number == (section + 1) as i32
                        && symbol.value == 0
                        && symbol.sym_type == 0)
                        .then(|| object.first_aux_record(i))
                        .flatten()
                        .map(|aux| Le::get_at::<u32>(aux, 0))
                })
            };
            if old.size_of_raw_data != new.size_of_raw_data
                && !(mingw
                    && auxiliary_length(object, section_index).is_some_and(|length| {
                        auxiliary_length(&objects[previous_object], previous_section) == Some(length)
                    }))
            {
                bail!(
                    "COMDAT `{}` has different sizes in {} ({}) and {} ({})",
                    String::from_utf8_lossy(key.name(object)),
                    objects[previous_object].name,
                    { old.size_of_raw_data },
                    object.name,
                    { new.size_of_raw_data }
                );
            }
        }
        LeaderSelection::ExactMatch => {
            if old.size_of_raw_data != new.size_of_raw_data
                || object.section_data(new) != objects[previous_object].section_data(old)
            {
                bail!(
                    "COMDAT `{}` has different contents in {} and {}",
                    String::from_utf8_lossy(key.name(object)),
                    objects[previous_object].name,
                    object.name
                );
            }
        }
        LeaderSelection::Largest => {
            if new.size_of_raw_data > old.size_of_raw_data {
                *previous = candidate;
            }
        }
    }
    Ok(())
}

/// Select every leader before output placement. This is necessarily a
/// separate pass: LARGEST may replace an earlier input,
/// and all associative sections must follow the final winner rather than the
/// first candidate encountered. `mingw` (a GNU-style link) merges ANY with
/// SAME_SIZE as lld's MinGW mode does; lld-link refuses the mix. Given
/// `force_multiple` (`/FORCE:MULTIPLE`), a duplicate that selection rejects
/// leaves the first copy in place and is reported there, as lld-link does.
pub fn select_comdats(
    par: &Par,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    mingw: bool,
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
) -> Result<Vec<Vec<bool>>> {
    select_comdats_policy(par, objects, info, None, force_multiple, SelectionPolicy::Standard { mingw })
}
/// GNU ld keeps the first copy and warns on size/content mismatches.
pub fn select_comdats_gnu(
    par: &Par,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    leaders: Option<Leaders<'_>>,
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
    warnings: &mut Vec<bald_pe_warning::Warning>,
) -> Result<Vec<Vec<bool>>> {
    select_comdats_policy(par, objects, info, leaders, force_multiple, SelectionPolicy::Gnu(warnings))
}
/// LLD preserves local identities of contributions that won when read and
/// were displaced later. Their external definitions still bind the final winner.
pub fn select_with_displaced<'a>(
    par: &Par,
    objects: &[CoffObject<'a>],
    info: &mut [Vec<Option<Comdat>>],
    leaders: Option<Leaders<'_>>,
    (mingw, msvc_ltcg): (bool, Option<MsvcCodegen<usize>>),
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
) -> Result<(Vec<Vec<bool>>, Vec<InputSectionRef>)> {
    let mut displaced = Vec::new();
    let policy = SelectionPolicy::TrackDisplaced { mingw, msvc_ltcg, displaced: &mut displaced };
    let mut kept = select_comdats_policy(par, objects, info, leaders, force_multiple, policy)?;
    if displaced.is_empty() {
        return Ok((kept, displaced));
    }
    for &input in &displaced {
        let oi = input.object().index();
        let si = input.section().index();
        if let Some(Comdat::Leader { key, .. }) = info[oi][si] {
            info[oi][si] = Some(Comdat::LocalOnly { key });
        }
        kept[oi][si] = true;
    }
    // Only objects holding a displaced leader change; resolving is idempotent
    // and redoing every object is expensive. Newly displaced sections, and
    // any error, follow in object order.
    let mut changed = vec![false; objects.len()];
    for input in &displaced {
        changed[input.object().index()] = true;
    }
    let associated: Vec<Result<Vec<InputSectionRef>>> = (par.iter(objects).zip(par.iter_mut(info)))
        .zip(par.iter_mut(&mut kept))
        .enumerate()
        .filter(|(oi, _)| changed[*oi])
        .map(|(oi, ((object, roles), selected))| {
            resolve_comdat_associations(object, roles, selected)?;
            // Preserve local references to displaced contributions without letting
            // their associative external definitions compete with the new group.
            let mut local = roles.iter().map(|role| matches!(role, Some(Comdat::LocalOnly { .. }))).collect::<Vec<_>>();
            resolve_comdat_associations(object, roles, &mut local)?;
            let mut displaced = Vec::new();
            for (si, (role, local)) in roles.iter_mut().zip(local).enumerate() {
                if local && let Some(Comdat::Associative { parent }) = *role {
                    *role = Some(Comdat::LocalOnlyAssociative { parent });
                    displaced.push(InputSectionRef::from_indices_unchecked(oi, si));
                }
            }
            Ok(displaced)
        })
        .collect();
    for more in associated {
        displaced.extend(more?);
    }
    Ok((kept, displaced))
}

enum SelectionPolicy<'a> {
    Standard { mingw: bool },
    Gnu(&'a mut Vec<bald_pe_warning::Warning>),
    TrackDisplaced { mingw: bool, msvc_ltcg: Option<MsvcCodegen<usize>>, displaced: &'a mut Vec<InputSectionRef> },
}

fn select_comdats_policy(
    par: &Par,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    leaders: Option<Leaders<'_>>,
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
    policy: SelectionPolicy<'_>,
) -> Result<Vec<Vec<bool>>> {
    let (mingw, gnu, displaced, msvc_ltcg) = match policy {
        SelectionPolicy::Standard { mingw } => (mingw, None, None, None),
        SelectionPolicy::Gnu(warnings) => (true, Some(warnings), None, None),
        SelectionPolicy::TrackDisplaced { mingw, msvc_ltcg, displaced } => (mingw, None, Some(displaced), msvc_ltcg),
    };
    // C2's copies have priority over earlier ones.
    let leaders = leaders.filter(|_| !matches!(msvc_ltcg, Some(MsvcCodegen::Combined(_))));
    let any = leaders.and_then(|leaders| AnyWinners::new(par, leaders.names.count(), info));
    let mut groups = vec![(Vec::new(), Vec::new()); info.len()];
    let mut kept: Vec<Vec<bool>> = par
        .iter(info)
        .zip(par.iter_mut(&mut groups))
        .enumerate()
        .map(|(object, (roles, (group, any_group)))| {
            let mut ids = leaders.map_or(&[][..], |leaders| &leaders.ids[object]);
            let sorted: Vec<(u32, u32)>;
            if !ids.is_sorted() {
                sorted = {
                    let mut ids = ids.to_vec();
                    ids.sort_unstable();
                    ids
                };
                ids = &sorted;
            }
            // A leader named by its section has no symbol, but its name may
            // be that of another's.
            let mut id_of = |section: usize, key: bald_pe_comdat::Key| {
                while ids.first().is_some_and(|&(at, _)| (at as usize) < section) {
                    ids.split_off_first();
                }
                let noted = ids.first().filter(|&&(at, id)| at as usize == section && id != u32::MAX);
                noted.map(|&(_, id)| id as usize).or_else(|| leaders?.names.lookup(key.name(&objects[object])))
            };
            roles
                .iter()
                .enumerate()
                .map(|(section, role)| {
                    if let Some(Comdat::Leader { key, selection }) = role {
                        // LINK accepts an unopposed NEWEST and rejects
                        // duplicates. GNU keeps the first and LLD rejects both.
                        let mut rule = selection.rule();
                        if rule == LeaderSelection::Newest && msvc_ltcg.is_some() {
                            rule = LeaderSelection::NoDuplicates;
                        } else if rule == LeaderSelection::Newest && gnu.is_none() {
                            return Err(bald_error::unsupported(format!(
                                "{}: COMDAT section {} has unsupported selection {}",
                                objects[object].name,
                                section + 1,
                                selection.wire()
                            )));
                        }
                        let autortfm = rule == LeaderSelection::AutoRtfmAny;
                        let mut name = None;
                        if let Some(any) = &any
                            && let Some(id) = id_of(section, *key)
                        {
                            if rule == LeaderSelection::Any {
                                any.first[id].fetch_min(any.before[object] + section as u32, Relaxed);
                                any_group.push((section as u32, id as u32));
                                return Ok(false);
                            }
                            any.mixed[id].store(true, Relaxed);
                            name = Some(names::Key::Id(id as u32));
                        }
                        group.push((
                            name.unwrap_or_else(|| names::Key::Name(key.name(&objects[object]))),
                            ComdatWinner {
                                input: InputSectionRef::from_indices_unchecked(object, section),
                                selection: if mingw && autortfm { LeaderSelection::Any } else { rule },
                                autortfm: !mingw && autortfm,
                                mixed: false,
                            },
                        ));
                    }
                    Ok(role.is_none() || matches!(role, Some(Comdat::Unique)))
                })
                .collect::<Result<Vec<_>>>()
        })
        .collect::<Result<Vec<_>>>()?;
    let mut groups: Vec<Vec<_>> = (par.into_iter(groups).zip(par.iter_mut(&mut kept)).enumerate())
        .map(|(object, ((mut group, any_group), kept))| {
            let Some(any) = &any else { return group };
            let before = group.len();
            for (section, id) in any_group {
                if any.mixed[id as usize].load(Relaxed) {
                    let input = InputSectionRef::from_indices_unchecked(object, section as usize);
                    let selection = LeaderSelection::Any;
                    group.push((names::Key::Id(id), ComdatWinner { input, selection, autortfm: false, mixed: false }));
                } else {
                    kept[section as usize] = any.first[id as usize].load(Relaxed) == any.before[object] + section;
                }
            }
            // As without IDs: in the order of the sections.
            if group.len() != before {
                group.sort_by_key(|(_, winner)| winner.input.section().index());
            }
            group
        })
        .collect();
    // C2 is first in the extraction list. LINK resolves native leaders
    // before comparing the generated contribution with their winner.
    // Rotate the group descriptors only, preserving object identities.
    if let Some(MsvcCodegen::Combined(generated)) = msvc_ltcg {
        ensure!(generated < groups.len(), "MSVC LTCG contribution is outside the COFF object list");
        groups[generated..].rotate_left(1);
    }
    // Each name's candidates retain input order even when independent names
    // are merged concurrently. Preserve the earliest input-order diagnostic.
    let error = bald_par::Mutex::new(None::<((usize, usize), anyhow::Error)>);
    let forced = bald_par::Mutex::new(Vec::new());
    let force = force_multiple.is_some();
    let displaced_inputs = bald_par::Mutex::new(Vec::new());
    let preferences = bald_par::Mutex::new(Vec::new());
    let mut winners = names::NameMap::from_keyed(par, &groups, |previous, mut candidate| {
        if gnu.is_some()
            && previous.selection != LeaderSelection::NoDuplicates
            && candidate.selection != LeaderSelection::NoDuplicates
        {
            if matches!(candidate.selection, LeaderSelection::SameSize | LeaderSelection::ExactMatch) {
                let (old_object, old_section) = (previous.input.object().index(), previous.input.section().index());
                let (new_object, new_section) = (candidate.input.object().index(), candidate.input.section().index());
                let old = &objects[old_object].sections[old_section];
                let new = &objects[new_object].sections[new_section];
                if old.size_of_raw_data != new.size_of_raw_data
                    || candidate.selection == LeaderSelection::ExactMatch
                        && objects[old_object].section_data(old) != objects[new_object].section_data(new)
                {
                    let warning = format!(
                        "warning: duplicate section `{}` has different size/contents",
                        String::from_utf8_lossy(objects[new_object].section_name_at(new_section))
                    );
                    forced.with(|forced| forced.push(((new_object, new_section), warning)));
                }
            }
            return;
        }
        if previous.selection == LeaderSelection::Any && candidate.selection == LeaderSelection::Any {
            // C2 pick-any takes priority over the native pick-any winner.
            if msvc_ltcg == Some(MsvcCodegen::Combined(candidate.input.object().index()))
                && previous.input.object() != candidate.input.object()
            {
                *previous = candidate;
            }
            return;
        }
        if previous.selection == LeaderSelection::AutoRtfmAny {
            previous.selection = LeaderSelection::Any;
        }
        if candidate.selection == LeaderSelection::AutoRtfmAny {
            candidate.selection = LeaderSelection::Any;
            if previous.selection == LeaderSelection::Any && !previous.autortfm && !previous.mixed {
                let (oi, si) = (candidate.input.object().index(), candidate.input.section().index());
                let Some(Comdat::Leader { key, .. }) = info[oi][si] else { unreachable!() };
                let name = key.name(&objects[oi]);
                let id = leaders.filter(|_| any.is_some()).and_then(|leaders| leaders.names.lookup(name));
                let key = id.map_or(names::Key::Name(name), |id| names::Key::Id(id as u32));
                preferences.with(|preferences| preferences.push((key, candidate)));
                previous.autortfm = true;
            }
        }
        if previous.selection == LeaderSelection::Any && candidate.selection == LeaderSelection::Any {
            return;
        }
        let old_input = previous.input;
        let merged = merge_comdat(previous, candidate, objects, info, mingw, msvc_ltcg.is_some());
        previous.mixed = true;
        if let Err(failure) = merged {
            let position = (candidate.input.object().index(), candidate.input.section().index());
            if force {
                let failure = failure.to_string();
                forced.with(|forced| forced.push((position, failure)));
                return;
            }
            error.with(|error| {
                if error.as_ref().is_none_or(|(old, _)| position < *old) {
                    *error = Some((position, failure));
                }
            });
        }
        if displaced.is_some() && previous.input != old_input {
            displaced_inputs.with(|displaced| displaced.push(old_input));
        }
    });
    if let Some((_, error)) = error.into_inner() {
        return Err(error);
    }
    // Resolve the AutoRTFM tie only for groups whose candidates were all ANY.
    // An ensuing LARGEST promotion must still compare against the input-order winner.
    for (key, preferred) in preferences.into_inner() {
        if let Some(winner) = winners.get_mut_keyed(key).filter(|winner| !winner.mixed) {
            *winner = preferred;
        }
    }
    if let Some(warnings) = gnu.or(force_multiple) {
        let mut forced = forced.into_inner();
        forced.sort_unstable();
        warnings.extend(forced.into_iter().map(|(_, warning)| warning.into()));
    }

    if winners.len() >= 16384 && rayon::current_num_threads() > 1 {
        let rows: Vec<_> = kept.iter_mut().map(|row| bald_parallel_write::SharedMut::new(row)).collect();
        winners.par_values(par).for_each(|winner| {
            // SAFETY: each section supplies exactly one leader key, so winners
            // have distinct input-section identities. All indices came from
            // the corresponding info rows used to allocate `kept` above.
            unsafe {
                rows[winner.input.object().index()].write(winner.input.section().index(), true);
            }
        });
    } else {
        for winner in winners.values() {
            kept[winner.input.object().index()][winner.input.section().index()] = true;
        }
    }
    // Associations never cross object boundaries. Resolve each object's
    // dropped sections and association chains independently, retaining input
    // order when selecting an error.
    let resolved: Vec<Result<()>> = par
        .iter_mut(&mut kept)
        .zip(par.iter(objects))
        .zip(par.iter(info))
        .map(|((kept, object), roles)| resolve_comdat_associations(object, roles, kept))
        .collect();
    for result in resolved {
        result?;
    }
    if let Some(displaced) = displaced {
        *displaced = displaced_inputs.into_inner();
    }
    Ok(kept)
}

fn resolve_comdat_associations(object: &CoffObject<'_>, roles: &[Option<Comdat>], kept: &mut [bool]) -> Result<()> {
    // Kept DWARF goes the way of its COMDAT, as GNU ld's linkonce does.
    for (section, keep) in kept.iter_mut().enumerate() {
        if object.is_droppable_section(section) && !object.is_kept_dwarf(section) {
            *keep = false;
        }
    }
    if bald_coff_types::is_arm64ec(object.header.machine) {
        bald_pe_comdat::ec::select_unwind(object, roles, kept);
    }
    // Most associations point directly to leaders. Allocate traversal state
    // only for chains, and walk those iteratively so valid bigobj inputs do
    // not exhaust a worker's stack.
    let mut chain_state: Option<Vec<u8>> = None;
    let mut chain = Vec::new();
    for section in 0..roles.len() {
        let Some(Comdat::Associative { parent }) = roles[section] else {
            continue;
        };
        let parent = parent.index();
        // MSVC also associates initializer fragments with ordinary sections.
        // Those parents keep their normal liveness, which the child follows.
        if !matches!(roles[parent], Some(Comdat::Associative { .. })) {
            kept[section] = kept[parent];
            continue;
        }
        let state = chain_state.get_or_insert_with(|| vec![0; roles.len()]);
        let mut current = section;
        while state[current] != 2 {
            if state[current] == 1 {
                bail!("{}: associative COMDAT cycle reaches section {}", object.name, current + 1);
            }
            state[current] = 1;
            chain.push(current);
            let Some(Comdat::Associative { parent }) = roles[current] else {
                break;
            };
            let parent = parent.index();
            current = parent;
        }
        let keep = kept[current];
        for current in chain.drain(..) {
            kept[current] = keep;
            state[current] = 2;
        }
    }
    Ok(())
}
