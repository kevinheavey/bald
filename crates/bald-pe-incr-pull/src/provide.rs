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

/// Check the image's stand-in copies (`State::stand_ins`) against the
/// changed objects, and record the ones `given_up` (`crate::given_up`'s
/// COMDATs) adds.
/// A copy that comes to stand for an object's it did not stand for before
/// must be that object's copy, byte for byte once relocated: a COMDAT's
/// copies can differ (one inlines what its own object defined), and a full
/// link lays out the provider's.
/// With a `pdb`, a copy standing for another object's must have no debug
/// records: the PDB keeps them in its owner's module.
pub fn stand_ins(
    state: &mut State,
    output: &[u8],
    objects: &[(usize, CoffObject<'_>)],
    given_up: &[Pinned],
    pdb: bool,
) -> Result<(), String> {
    bald_par::temp_root(|par| stand_ins_in(par, state, output, objects, given_up, pdb))
}

fn stand_ins_in(
    par: &bald_par::Par,
    state: &mut State,
    output: &[u8],
    objects: &[(usize, CoffObject<'_>)],
    given_up: &[Pinned],
    pdb: bool,
) -> Result<(), String> {
    use bald_par::ParIteratorExt;
    use rayon::prelude::*;
    let defined: Vec<(usize, FxHashSet<u128>)> =
        par.iter(objects).map_par(|par, (index, object)| (*index, defined_keys(par, object))).collect();
    let owns = |index: usize, key: u128| {
        state.objects[index].detail.as_ref().is_some_and(|detail| detail.pinned.iter().any(|pin| pin.key == key))
    };
    let new_copy = |key: u128, owner: bool| {
        defined.iter().any(|(index, keys)| keys.contains(&key) && (owner || !owns(*index, key)))
    };
    let changed_copy = "a changed object provides a COMDAT whose copy in the image stands for another object's";
    let mut kept = Vec::new();
    for &(key, provider) in &state.stand_ins {
        // Its owner provides it again, and lays it out as its own.
        if defined.iter().any(|(index, keys)| keys.contains(&key) && owns(*index, key)) {
            continue;
        }
        if new_copy(key, false) {
            return Err(changed_copy.into());
        }
        let provider = if state.in_patch.contains(&(provider as usize)) {
            provider_of(par, state, key)
                .ok_or("no other object provides a COMDAT whose copy in the image stood for its own")?
        } else {
            provider as usize
        };
        kept.push((key, provider as u32));
    }
    for pin in given_up {
        if new_copy(pin.key, true) {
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
            && find(state, &[provider as usize], |object| bald_pe_incr_same_copy::same_copy(state, output, object, key))
                .is_none()
        {
            return Err("a COMDAT copy the image keeps differs from the copy of the object it would stand for".into());
        }
    }
    state.stand_ins = kept;
    if pdb && !state.stand_ins.is_empty() && !literals_only(state) {
        return Err("a shared COMDAT changed debug ownership; rebuild its PDB in full".into());
    }
    Ok(())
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

/// Whether every copy the image keeps for another object's
/// (`State::stand_ins`) is a string literal (`??_C@`) outside code, as its
/// provider defines it: CodeView describes none, so its owner changing
/// moves no debug record (a version bump renames its version strings).
pub fn literals_only(state: &State) -> bool {
    state.stand_ins.iter().all(|&(key, provider)| {
        let literal = |object: &CoffObject<'_>| {
            object.symbols.iter().any(|symbol| {
                let name = object.symbol_name(symbol);
                symbol.section_number > 0
                    && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    && name.starts_with(b"??_C@")
                    && bald_pe_incr_state::state::name_key(name) == key
                    && object
                        .sections
                        .get(symbol.section_number as usize - 1)
                        .is_some_and(|section| section.characteristics & bald_coff_types::IMAGE_SCN_CNT_CODE == 0)
            })
        };
        find(state, &[provider as usize], literal).is_some()
    })
}

/// The first of the objects that defines `key`, each archive read once. An
/// input that cannot be read counts as not defining it.
fn defines(par: &bald_par::Par, state: &State, indexes: &[usize], key: u128) -> Option<usize> {
    find(state, indexes, |object| defined_keys(par, object).contains(&key))
}

/// The first of the objects `test` holds for, each archive read once.
fn find(state: &State, indexes: &[usize], test: impl Fn(&CoffObject<'_>) -> bool) -> Option<usize> {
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
        let archive = bald_par::temp_root(|par| bald_coff_archive::Archive::parse(par, &data)).ok()?;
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

fn map(path: &str) -> Option<memmap2::Mmap> {
    let file = std::fs::File::open(path).ok()?;
    // SAFETY: a read-only map of an input the relink cache proved
    // unchanged; the patch only reads it.
    unsafe { memmap2::Mmap::map(&file) }.ok()
}
