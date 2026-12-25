//! The COMDAT copies a patch keeps in place for other objects' (`place`
//! keeps the old copy of a shared COMDAT its object stopped providing): each
//! stands for the copy of an object the patch leaves alone, which a full
//! link would select. With no such object, a full link leaves the name
//! undefined; when a changed object provides one, its copy may differ.
use bald_coff::CoffObject;
use bald_pe_incr_model::Pinned;
use bald_pe_incr_state::state::State;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;
use std::ops::ControlFlow;

use crate::defined_keys;
use bald_pe_incr_same_copy::{alone, literal, same_copy};
use bald_pe_incr_state::state::name_key;

/// Commit only to the state whose providers and debug ownership were checked.
pub struct VerifiedStandIns<'a> {
    target: &'a mut Vec<(u128, u32)>,
    kept: Vec<(u128, u32)>,
}

impl VerifiedStandIns<'_> {
    pub fn install(self) {
        *self.target = self.kept;
    }
}

/// New stand-ins must match their provider byte for byte after relocation,
/// and it may bring no data beside its copy, which the image would lack.
/// With a PDB, changing owners must also leave no stale CodeView records.
pub fn stand_ins<'a>(
    par: &bald_par::Par,
    state: &'a mut State,
    output: &[u8],
    objects: &[(usize, CoffObject<'_>)],
    given_up: &[Pinned],
    pdb: bool,
) -> Result<VerifiedStandIns<'a>, String> {
    use bald_par::ParIteratorExt;
    use rayon::prelude::*;
    let defined: Vec<(usize, FxHashSet<u128>)> =
        par.iter(objects).map_par(|par, (index, object)| (*index, defined_keys(par, object))).collect();
    let pins = OnceCell::new();
    let owns = |index: usize, key: u128| {
        pins.get_or_init(|| {
            let pinned = |&(index, _): &(usize, _)| {
                let detail = state.objects[index].detail.as_ref();
                detail.into_iter().flat_map(move |detail| detail.pinned.iter().map(move |pin| (index, pin.key)))
            };
            defined.iter().flat_map(pinned).collect::<FxHashSet<(usize, u128)>>()
        })
        .contains(&(index, key))
    };
    let new_copy = |key: u128| defined.iter().any(|(_, keys)| keys.contains(&key));
    let other_copy = |key: u128| defined.iter().any(|(index, keys)| keys.contains(&key) && !owns(*index, key));
    let changed_copy = "a changed object provides a COMDAT whose copy in the image stands for another object's";
    // A literal's name spells its contents: a changed object's copy is the image's.
    let mut again: FxHashMap<u128, Vec<usize>> = FxHashMap::default();
    if !state.stand_ins.is_empty() {
        for (at, object) in objects {
            for key in object.symbols.iter().filter(|s| literal(object, s)).map(|s| name_key(object.symbol_name(&s))) {
                again.entry(key).or_default().push(*at);
            }
        }
    }
    // Each kept name's provider, or why it needs one looked up, up to the
    // first that no patch can keep.
    let mut sought: Vec<(u128, Result<usize, Option<&Pinned>>)> = Vec::new();
    let mut refused = false;
    for &(key, provider) in &state.stand_ins {
        // Its owner provides it again, and lays it out as its own.
        if defined.iter().any(|(index, keys)| keys.contains(&key) && owns(*index, key)) {
            continue;
        }
        let again = again.get(&key).map_or(&[][..], Vec::as_slice);
        if other_copy(key) && again.is_empty() {
            refused = true;
            break;
        }
        let gone = state.in_patch.contains(&(provider as usize)) && !again.contains(&(provider as usize));
        sought.push((key, if gone { Err(None) } else { Ok(provider as usize) }));
    }
    for pin in given_up {
        if refused || new_copy(pin.key) {
            refused = true;
            break;
        }
        sought.push((pin.key, Err(Some(pin))));
    }
    let providers =
        providers_of(par, state, sought.iter().filter(|(_, at)| at.is_err()).map(|(key, _)| *key).collect());
    let mut kept = Vec::new();
    for (key, provider) in sought {
        let provider = match (provider, providers.get(&key)) {
            (Ok(provider), _) | (Err(_), Some(&provider)) => provider,
            (Err(None), None) => {
                return Err("no other object provides a COMDAT whose copy in the image stood for its own".into());
            }
            (Err(Some(pin)), None) => {
                return Err(format!(
                    "a changed object gives up the COMDAT it had at {:#x}, which something else uses and no other object provides",
                    pin.rva
                ));
            }
        };
        kept.push((key, provider as u32));
    }
    if refused {
        return Err(changed_copy.into());
    }
    kept.sort_unstable();
    kept.dedup_by_key(|entry| entry.0);
    check_copies(par, state, output, &kept, pdb)?;
    // A movable COMDAT may have no remaining callers, yet another
    // changed input still defines it. Release its old binding before
    // selection so the first remaining copy wins in either patch order.
    if defined.len() > 1 {
        let mut release = FxHashSet::default();
        for (index, keys) in &defined {
            let Some(detail) = &state.objects[*index].detail else { continue };
            let slots = state.slots(detail);
            for pin in &detail.pinned {
                if !keys.contains(&pin.key)
                    && slots.at(pin.rva).is_some_and(|s| bald_pe_incr_model::keys::shared(&s.key))
                    && state.movable(pin.key)
                    && other_copy(pin.key)
                {
                    release.insert(pin.key);
                }
            }
        }
        Release(release).apply(state, &defined);
    }
    Ok(VerifiedStandIns { target: &mut state.stand_ins, kept })
}

/// Refuse an object that keeps a copy of a COMDAT an earlier one gained
/// (`State::shadowed`, but for `before`) with data beside it, which a full
/// link, keeping the other copy, would leave out.
pub fn shadowed_data(
    par: &bald_par::Par,
    state: &State,
    before: &[u128],
    objects: &[(usize, CoffObject<'_>)],
) -> Result<(), String> {
    let refused = || Err("a COMDAT copy the image keeps brings data another object's copy would replace".into());
    let mut keys: FxHashMap<usize, FxHashSet<u128>> = FxHashMap::default();
    for &key in state.shadowed.iter().filter(|key| before.binary_search(key).is_err()) {
        let Some(bald_pe_incr_model::Resolved::Defined { rva, .. }) = state.resolve_key(key) else { return refused() };
        let Some(owner) = state.owner_of(rva) else { return refused() };
        keys.entry(owner).or_default().insert(key);
    }
    for (index, object) in objects {
        if let Some(keys) = keys.remove(index)
            && alone(object, &keys).len() != keys.len()
        {
            return refused();
        }
    }
    let mut owners: Vec<usize> = keys.keys().copied().collect();
    owners.sort_unstable();
    let _ = visit(par, state, &owners, &mut |index, object| {
        let alone = alone(object, &keys[&index]);
        keys.entry(index).or_default().retain(|key| !alone.contains(key));
        ControlFlow::Continue(())
    });
    if keys.values().any(|keys| !keys.is_empty()) { refused() } else { Ok(()) }
}

/// A retired COMDAT must lose its pins and its binding together.
struct Release(FxHashSet<u128>);

impl Release {
    fn apply(self, state: &mut State<'_>, defined: &[(usize, FxHashSet<u128>)]) {
        if self.0.is_empty() {
            return;
        }
        for (index, _) in defined {
            if let Some(detail) = &mut state.objects[*index].detail {
                detail.pinned.retain(|pin| !self.0.contains(&pin.key));
            }
        }
        for key in self.0 {
            state.add(key, bald_pe_incr_model::Resolved::Gone);
        }
    }
}

/// For each of `keys`, an object the patch leaves alone that defines it,
/// read from its input: the name's recorded referrers first, which usually
/// hold a copy. Inputs are read for all names together: each name on its own
/// read a provider of thousands of them once for each.
fn providers_of(par: &bald_par::Par, state: &State, mut keys: Vec<u128>) -> FxHashMap<u128, usize> {
    let mut found = FxHashMap::default();
    keys.sort_unstable();
    keys.dedup();
    let mut wanted: FxHashSet<u128> = keys.iter().copied().collect();
    let others = |index: &usize| !state.in_patch.contains(index);
    let mut open: Vec<(u128, Vec<usize>)> =
        keys.iter().map(|&key| (key, referrers(state, key).into_iter().filter(others).collect())).collect();
    // The first referrer of each name, then the second of those it does not define.
    let (mut read, mut defines) = (FxHashSet::default(), FxHashSet::default());
    for round in 0.. {
        let mut next: Vec<usize> = open.iter().filter_map(|(_, referrers)| referrers.get(round).copied()).collect();
        if next.is_empty() {
            break;
        }
        next.sort_unstable();
        next.retain(|&index| read.insert(index));
        let _ = visit(par, state, &next, &mut |index, object| {
            defines.extend(definitions(par, object, &wanted).into_iter().map(|(key, _)| (index, key)));
            ControlFlow::Continue(())
        });
        open.retain(|(key, referrers)| match referrers.get(round) {
            Some(&index) if defines.contains(&(index, *key)) => {
                wanted.remove(key);
                found.insert(*key, index);
                false
            }
            _ => true,
        });
    }
    if open.is_empty() {
        return found;
    }
    let rest: Vec<usize> = (0..state.objects.len()).filter(others).collect();
    let (loose, archives) = grouped(state, &rest);
    let _ = visit_loose(state, &loose, &mut |index, object| {
        for (key, _) in definitions(par, object, &wanted) {
            wanted.remove(&key);
            found.insert(key, index);
        }
        if wanted.is_empty() { ControlFlow::Break(()) } else { ControlFlow::Continue(()) }
    });
    // Archives are asked in the order of their first objects, less the
    // name's referrers.
    let mut asked: Vec<Option<FxHashMap<u128, usize>>> = vec![None; archives.len()];
    for (key, referrers) in open {
        if !wanted.contains(&key) {
            continue;
        }
        let first = |members: &[Member<'_>]| members.iter().map(|m| m.1).find(|index| !referrers.contains(index));
        let mut order: Vec<(usize, usize)> =
            archives.iter().enumerate().filter_map(|(at, (_, members))| Some((first(members)?, at))).collect();
        order.sort_unstable();
        for (_, at) in order {
            let firsts = asked[at].get_or_insert_with(|| {
                let mut firsts = FxHashMap::default();
                let (path, members) = &archives[at];
                let _ = visit_members(par, path, members, &mut |index, object| {
                    for (key, _) in definitions(par, object, &wanted) {
                        firsts.entry(key).or_insert(index);
                    }
                    if firsts.len() == wanted.len() { ControlFlow::Break(()) } else { ControlFlow::Continue(()) }
                });
                firsts
            });
            if let Some(&index) = firsts.get(&key) {
                wanted.remove(&key);
                found.insert(key, index);
                break;
            }
        }
    }
    found
}

/// The objects the link records as referring to `key`: the full link's
/// short lists (`State::referencers`) and the patches'.
fn referrers(state: &State, key: u128) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    if let Ok(at) = state.names.search(key)
        && let Ok(i) = state.referencers.binary_search_by_key(&(at as u32), |r| r.0)
    {
        let start = state.referencers[i].1 as usize;
        let end = state.referencers.get(i + 1).map_or(state.referencer_objects.len(), |next| next.1 as usize);
        out.extend(state.referencer_objects[start..end].iter().map(|&o| o as usize));
    }
    let start = state.referenced.partition_point(|r| r.0 < key);
    out.extend(state.referenced[start..].iter().take_while(|r| r.0 == key).map(|r| r.1 as usize));
    out.retain(|&index| index < state.objects.len());
    out.sort_unstable();
    out.dedup();
    out
}

/// Whether each new entry of `kept` stands for its provider's copy, which
/// brings no other data, and with a PDB whether every entry is a string literal, which has no CodeView
/// records to move.
fn check_copies(
    par: &bald_par::Par,
    state: &State,
    output: &[u8],
    kept: &[(u128, u32)],
    pdb: bool,
) -> Result<(), String> {
    let mut copies: FxHashSet<(u128, u32)> =
        kept.iter().copied().filter(|entry| state.stand_ins.binary_search(entry).is_err()).collect();
    let mut literals: FxHashSet<(u128, u32)> = kept.iter().copied().filter(|_| pdb).collect();
    let mut keys: FxHashMap<usize, FxHashSet<u128>> = FxHashMap::default();
    for &(key, provider) in copies.union(&literals) {
        keys.entry(provider as usize).or_default().insert(key);
    }
    let mut providers: Vec<usize> = keys.keys().copied().collect();
    providers.sort_unstable();
    let mut slots = FxHashMap::default();
    let _ = visit(par, state, &providers, &mut |index, object| {
        let mut firsts = FxHashSet::default();
        let lone = OnceCell::new();
        for (key, at) in definitions(par, object, &keys[&index]) {
            let (entry, symbol) = ((key, index as u32), &object.symbols.at(at));
            if firsts.insert(key)
                && copies.contains(&entry)
                && same_copy((state, &mut slots), output, object, symbol, key)
                && lone.get_or_init(|| alone(object, &keys[&index])).contains(&key)
            {
                copies.remove(&entry);
            }
            if literals.contains(&entry) && literal(object, symbol) {
                literals.remove(&entry);
            }
        }
        ControlFlow::Continue(())
    });
    if !copies.is_empty() {
        return Err("a COMDAT copy the image keeps differs from the copy of the object it would stand for".into());
    }
    if !literals.is_empty() {
        return Err("a shared COMDAT changed debug ownership; rebuild its PDB in full".into());
    }
    Ok(())
}

/// The symbols, in order, with which `object` defines names in `wanted`.
fn definitions(par: &bald_par::Par, object: &CoffObject<'_>, wanted: &FxHashSet<u128>) -> Vec<(u128, usize)> {
    use rayon::prelude::*;
    let wanted = |(at, s): (usize, bald_coff_types::Symbol)| {
        let defined = s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0;
        let key = defined.then(|| name_key(object.symbol_name(&s)))?;
        wanted.contains(&key).then_some((key, at))
    };
    if object.symbols.len() < 4096 {
        object.symbols.iter().enumerate().filter_map(wanted).collect()
    } else {
        object.symbols.par_iter(par).enumerate().filter_map(wanted).collect()
    }
}

/// A member's name in its archive, and its object.
type Member<'s> = (&'s str, usize);

/// The loose ones of the objects, and each archive's with its path, in the
/// order of its first.
fn grouped<'s>(state: &'s State, indexes: &[usize]) -> (Vec<usize>, Vec<(&'s str, Vec<Member<'s>>)>) {
    let mut loose = Vec::new();
    let mut archives: Vec<(&str, Vec<Member<'_>>)> = Vec::new();
    let mut places = FxHashMap::default();
    for &index in indexes {
        let name = state.objects[index].name.as_str();
        let archive = state.archives.iter().find_map(|(path, _)| {
            name.strip_prefix(path.as_str())?.strip_prefix('(')?.strip_suffix(')').map(|member| (path.as_str(), member))
        });
        match archive {
            Some((path, member)) => {
                let place = *places.entry(path).or_insert(archives.len());
                if place == archives.len() {
                    archives.push((path, Vec::new()));
                }
                archives[place].1.push((member, index));
            }
            None if name.starts_with('<') => {}
            None => loose.push(index),
        }
    }
    (loose, archives)
}

type Visit<'v> = &'v mut dyn FnMut(usize, &CoffObject<'_>) -> ControlFlow<()>;

/// Read the objects, loose ones first, each input once. One that cannot be
/// read is passed over.
fn visit(par: &bald_par::Par, state: &State, indexes: &[usize], each: Visit<'_>) -> ControlFlow<()> {
    let (loose, archives) = grouped(state, indexes);
    visit_loose(state, &loose, each)?;
    archives.into_iter().try_for_each(|(path, members)| visit_members(par, path, &members, each))
}

fn visit_loose(state: &State, indexes: &[usize], each: Visit<'_>) -> ControlFlow<()> {
    for &index in indexes {
        let name = &state.objects[index].name;
        if let Some(data) = map(name)
            && let Ok(object) = CoffObject::parse(name.clone(), &data)
        {
            each(index, &object)?;
        }
    }
    ControlFlow::Continue(())
}

/// Read `wanted` of an archive, in its members' order.
fn visit_members(par: &bald_par::Par, path: &str, wanted: &[Member<'_>], each: Visit<'_>) -> ControlFlow<()> {
    let mut wanted = wanted.to_vec();
    wanted.sort_unstable();
    let Some(data) = map(path) else { return ControlFlow::Continue(()) };
    let Ok(archive) = bald_coff_archive::Archive::parse(par, &data) else { return ControlFlow::Continue(()) };
    for ((_, member), name) in archive.members.iter().zip(&archive.names) {
        let bald_coff_archive::Member::Coff(body) = member else { continue };
        let named = &wanted[wanted.partition_point(|(wanted, _)| *wanted < name.as_ref())..];
        let mut named = named.iter().take_while(|(wanted, _)| *wanted == name.as_ref()).peekable();
        if named.peek().is_some()
            && let Ok(object) = CoffObject::parse(name.to_string(), body)
        {
            named.try_for_each(|&(_, index)| each(index, &object))?;
        }
    }
    ControlFlow::Continue(())
}

/// A read-only map of an input the relink cache proved unchanged.
pub fn map(path: &str) -> Option<memmap2::Mmap> {
    let file = std::fs::File::open(path).ok()?;
    // SAFETY: a read-only map of an input the relink cache proved
    // unchanged; the patch only reads it.
    unsafe { memmap2::Mmap::map(&file) }.ok()
}
