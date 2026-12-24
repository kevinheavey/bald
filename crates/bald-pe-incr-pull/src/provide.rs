//! The COMDAT copies a patch keeps in place for other objects' (`place`
//! keeps the old copy of a shared COMDAT its object stopped providing): each
//! stands for the copy of an object the patch leaves alone, which a full
//! link would select. With no such object, a full link leaves the name
//! undefined; when a changed object provides one, its copy may differ.
use bald_coff::CoffObject;
use bald_pe_incr_model::Pinned;
use bald_pe_incr_state::state::State;
use rustc_hash::FxHashSet;

use crate::defined_keys;
use bald_pe_incr_same_copy::literal;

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
    let owns = |index: usize, key: u128| {
        state.objects[index].detail.as_ref().is_some_and(|detail| detail.pinned.iter().any(|pin| pin.key == key))
    };
    let new_copy = |key: u128| defined.iter().any(|(_, keys)| keys.contains(&key));
    let other_copy = |key: u128| defined.iter().any(|(index, keys)| keys.contains(&key) && !owns(*index, key));
    let changed_copy = "a changed object provides a COMDAT whose copy in the image stands for another object's";
    // A literal's name spells its contents: a changed object's copy is the image's.
    let definers = |key| objects.iter().filter(|(_, o)| literal(o, key)).map(|(at, _)| *at).collect::<Vec<_>>();
    let mut kept = Vec::new();
    for &(key, provider) in &state.stand_ins {
        // Its owner provides it again, and lays it out as its own.
        if defined.iter().any(|(index, keys)| keys.contains(&key) && owns(*index, key)) {
            continue;
        }
        let again = definers(key);
        if other_copy(key) && again.is_empty() {
            return Err(changed_copy.into());
        }
        let provider = if state.in_patch.contains(&(provider as usize)) && !again.contains(&(provider as usize)) {
            provider_of(par, state, key)
                .ok_or("no other object provides a COMDAT whose copy in the image stood for its own")?
        } else {
            provider as usize
        };
        kept.push((key, provider as u32));
    }
    for pin in given_up {
        if new_copy(pin.key) {
            return Err(changed_copy.into());
        }
        let provider = provider_of(par, state, pin.key).ok_or_else(|| {
            format!(
                "a changed object gives up the COMDAT it had at {:#x}, which something else uses and no other object provides",
                pin.rva
            )
        })?;
        kept.push((pin.key, provider as u32));
    }
    kept.sort_unstable();
    kept.dedup_by_key(|entry| entry.0);
    for &(key, provider) in &kept {
        if state.stand_ins.binary_search(&(key, provider)).is_err()
            && find(par, state, &[provider as usize], |object| {
                bald_pe_incr_same_copy::same_copy(state, output, object, key) && alone(object, key)
            })
            .is_none()
        {
            return Err("a COMDAT copy the image keeps differs from the copy of the object it would stand for".into());
        }
    }
    if pdb && !literals_only(par, state, &kept) {
        return Err("a shared COMDAT changed debug ownership; rebuild its PDB in full".into());
    }
    // A movable COMDAT may have no remaining callers, yet another
    // changed input still defines it. Release its old binding before
    // selection so the first remaining copy wins in either patch order.
    if defined.len() > 1 {
        let mut release = FxHashSet::default();
        for (index, keys) in &defined {
            let Some(detail) = &state.objects[*index].detail else { continue };
            for pin in &detail.pinned {
                if !keys.contains(&pin.key)
                    && state.slot_of(detail, pin.rva).is_some_and(|s| bald_pe_incr_model::keys::shared(&s.key))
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
    let kept = state.shadowed.iter().filter(|key| before.binary_search(key).is_err()).any(|&key| {
        let Some(bald_pe_incr_model::Resolved::Defined { rva, .. }) = state.resolve_key(key) else { return true };
        let Some(owner) = state.owner_of(rva) else { return true };
        match objects.iter().find(|(index, _)| *index == owner) {
            Some((_, object)) => !alone(object, key),
            None => find(par, state, &[owner], |object| alone(object, key)).is_none(),
        }
    });
    if kept {
        return Err("a COMDAT copy the image keeps brings data another object's copy would replace".into());
    }
    Ok(())
}

/// Whether `object` defines the COMDAT `key`, which brings no other data.
fn alone(object: &CoffObject<'_>, key: u128) -> bool {
    let Ok(roles) = bald_pe_comdat::comdat_info(object) else { return false };
    let leader = roles.iter().position(|role| {
        matches!(role, Some(bald_pe_comdat::Comdat::Leader { key: name, .. })
            if bald_pe_incr_state::state::name_key(name) == key)
    });
    leader.is_some_and(|leader| !bald_pe_comdat::brings_data(object, &roles, leader))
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

/// An object the patch leaves alone that defines `key`, read from its
/// input: the name's recorded referrers first, which usually hold a copy.
fn provider_of(par: &bald_par::Par, state: &State, key: u128) -> Option<usize> {
    let others = |index: &usize| !state.in_patch.contains(index);
    let referrers: Vec<usize> = referrers(state, key).into_iter().filter(others).collect();
    if let Some(&index) = referrers.iter().find(|&&index| defines(par, state, &[index], key).is_some()) {
        return Some(index);
    }
    let rest: Vec<usize> = (0..state.objects.len()).filter(others).filter(|index| !referrers.contains(index)).collect();
    defines(par, state, &rest, key)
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

/// String literals have no CodeView records to move.
fn literals_only(par: &bald_par::Par, state: &State, kept: &[(u128, u32)]) -> bool {
    kept.iter().all(|&(key, provider)| find(par, state, &[provider as usize], |o| literal(o, key)).is_some())
}

/// The first of the objects that defines `key`, each archive read once. An
/// input that cannot be read counts as not defining it.
fn defines(par: &bald_par::Par, state: &State, indexes: &[usize], key: u128) -> Option<usize> {
    find(par, state, indexes, |object| defined_keys(par, object).contains(&key))
}

/// The first of the objects `test` holds for, each archive read once.
fn find(
    par: &bald_par::Par,
    state: &State,
    indexes: &[usize],
    test: impl Fn(&CoffObject<'_>) -> bool,
) -> Option<usize> {
    let has = |name: &str, data: &[u8]| CoffObject::parse(name.to_owned(), data).is_ok_and(|o| test(&o));
    let mut members: Vec<(&str, Vec<(&str, usize)>)> = Vec::new();
    for &index in indexes {
        let name = state.objects[index].name.as_str();
        let archive = state.archives.iter().find_map(|(path, _)| {
            name.strip_prefix(path.as_str())?.strip_prefix('(')?.strip_suffix(')').map(|member| (path.as_str(), member))
        });
        match archive {
            Some((path, member)) => match members.iter_mut().find(|(p, _)| *p == path) {
                Some((_, wanted)) => wanted.push((member, index)),
                None => members.push((path, vec![(member, index)])),
            },
            None if name.starts_with('<') => {}
            None => {
                if map(name).is_some_and(|data| has(name, &data)) {
                    return Some(index);
                }
            }
        }
    }
    members.into_iter().find_map(|(path, wanted)| {
        let data = map(path)?;
        let archive = bald_coff_archive::Archive::parse(par, &data).ok()?;
        archive.members.iter().zip(&archive.names).find_map(|((_, member), name)| match member {
            bald_coff_archive::Member::Coff(body) => wanted
                .iter()
                .find(|(wanted, _)| *wanted == name.as_ref())
                .filter(|_| has(name, body))
                .map(|&(_, index)| index),
            bald_coff_archive::Member::Thin(_)
            | bald_coff_archive::Member::Import(_)
            | bald_coff_archive::Member::Meta => None,
        })
    })
}

/// A read-only map of an input the relink cache proved unchanged.
pub fn map(path: &str) -> Option<memmap2::Mmap> {
    let file = std::fs::File::open(path).ok()?;
    // SAFETY: a read-only map of an input the relink cache proved
    // unchanged; the patch only reads it.
    unsafe { memmap2::Mmap::map(&file) }.ok()
}
