//! COMDAT groups that define no global name, so that the image does not
//! tell whose copy it has: an initializer meant to run once
//! (`asan.module_ctor`), or that of an inline variable which clang puts
//! outside the group (RISC-V's `.sbss`), where GCC's has the variable. The
//! full link recorded every object's signatures, which tell who shares one.
use super::{Key, Order, key_of};
use bald_elf_replace::Changed;
use bald_elf_replace_copies::Told;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::{recorded, stable};
use bald_elf_types::SHF_ALLOC;
use bald_input_cache_format::EntryView;
use bald_input_name::name_key;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const UNKNOWN: &str = "whose copy of a COMDAT group without names the link keeps is unknown";

/// The signatures of the loaded COMDAT groups of `object`, each with whether
/// the group defines a global name.
fn signatures<'a>(object: &Object<'a>) -> Vec<(&'a [u8], bool)> {
    let loaded = |&i: &usize| object.elf.sections.get(i).is_some_and(|s| s.flags & SHF_ALLOC != 0 && s.size != 0);
    let told = Told::of(object);
    let groups = object.groups.iter().zip(&told);
    let groups = groups.filter(|(group, _)| group.comdat && group.members.iter().any(loaded));
    groups.map(|(group, told)| (group.signature, !told.0.is_empty())).collect()
}

/// An unchanged object that has a group.
struct Sharer {
    key: String,
    /// It is as the full link recorded it.
    recorded: bool,
}

/// Mark each such group of the changed objects `asked` that an unchanged,
/// earlier object has as lost (`Old::beaten`). Fail where the image's copy
/// may be another's than the link keeps now.
pub fn settle(order: &Order<'_, '_, '_, '_>, changed: &mut [Changed<'_>], asked: &[usize]) -> Result<(), String> {
    let (par, shelf) = (order.par, order.shelf);
    let key = |name: &[u8]| name_key(shelf.keys, name);
    let nameless = |k: &usize| {
        let all = signatures(&changed[*k].object).into_iter();
        all.filter(|(_, named)| !named).map(|(signature, _)| signature).collect()
    };
    let has: Vec<Vec<&[u8]>> = asked.iter().map(nameless).collect();
    // The groups each had in the full link: all, and those it has no more,
    // but for the ones whose signature it defined.
    let had: Vec<(FxHashSet<Key>, Vec<Key>)> = (asked.iter())
        .map(|&k| {
            let Some(entry) = recorded(par, shelf.loaded, &changed[k].key) else { return Default::default() };
            let all: FxHashSet<Key> = entry.sig().iter().map(key_of).collect();
            let groups = changed[k].object.groups.iter().filter(|group| group.comdat);
            let now: FxHashSet<Key> = groups.map(|group| key(group.signature)).collect();
            let mut gone: FxHashSet<Key> = all.difference(&now).copied().collect();
            if !gone.is_empty() {
                entry.meta().iter().filter(super::defines).for_each(|meta| _ = gone.remove(&key_of(meta)));
            }
            (all, gone.into_iter().collect())
        })
        .collect();
    let wanted: FxHashSet<Key> = has.iter().flatten().map(|name| key(name)).collect();
    let gone: FxHashSet<Key> = had.iter().flat_map(|(_, gone)| gone).copied().collect();
    if wanted.is_empty() && gone.is_empty() {
        return Ok(());
    }
    // How many objects have each signature.
    let mut holders: FxHashMap<&[u8], usize> = FxHashMap::default();
    for &k in asked {
        let groups = changed[k].object.groups.iter().filter(|group| group.comdat);
        let signatures: FxHashSet<&[u8]> = groups.map(|group| group.signature).collect();
        signatures.into_iter().for_each(|signature| *holders.entry(signature).or_default() += 1);
    }
    let several = has.iter().flatten().copied().filter(|name| holders.get(name).is_some_and(|&count| count > 1));
    let several: FxHashSet<&[u8]> = several.collect();
    let sharers = sharers(par, shelf, changed, (&wanted, &gone))?;
    for ((&k, has), (all, gone)) in asked.iter().zip(&has).zip(&had) {
        let place = |sharer: &Sharer| order.before(&sharer.key, &changed[k].key).ok_or(UNKNOWN);
        for gone in gone {
            // What it leaves was the image's copy, unless one came before.
            let shared = sharers.get(gone).map_or(&[][..], Vec::as_slice);
            if !shared.is_empty() && !shared.iter().map(place).collect::<Result<Vec<_>, _>>()?.contains(&true) {
                return Err(UNKNOWN.into());
            }
        }
        let mut beaten = Vec::new();
        for &name in has {
            let shared = sharers.get(&key(name)).map_or(&[][..], Vec::as_slice);
            // Of two edited objects one keeps the group. If that gained it
            // now, no record would say so when another edit takes it away.
            let gained = !all.contains(&key(name));
            if shared.is_empty() && !(gained && several.contains(name)) {
                continue;
            }
            // One a patch laid out may have come to share the group since.
            let first = shared.iter().map(|sharer| Ok((sharer.recorded, place(sharer)?)));
            let first = first.collect::<Result<Vec<_>, &str>>()?;
            if first.contains(&(true, true)) {
                beaten.push(name.to_vec());
            } else if gained || first.iter().any(|&(recorded, _)| !recorded) {
                return Err(UNKNOWN.into());
            }
        }
        if let Some(lost) = &mut changed[k].old.beaten {
            lost.extend(beaten);
        }
    }
    Ok(())
}

/// The unchanged objects that have a group of each of the `wanted`
/// signatures, or a nameless one of each of the `gone`.
fn sharers(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    (wanted, gone): (&FxHashSet<Key>, &FxHashSet<Key>),
) -> Result<FxHashMap<Key, Vec<Sharer>>, String> {
    let edited = changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none());
    let edited: FxHashSet<&str> = edited.map(|c| c.key.as_str()).collect();
    let placed = shelf.state.iter().flat_map(|state| &state.objects).filter(|object| object.present.is_none());
    let placed: FxHashSet<&str> = placed.map(|object| object.key.as_str()).collect();
    let asked = |signature: &Key| wanted.contains(signature) || gone.contains(signature);
    let entries: Vec<(&[u8], &EntryView<'_>)> = shelf.loaded.index.iter().map(|(&key, entry)| (key, entry)).collect();
    let mut found: Vec<(String, bool, Vec<Key>)> = (par.into_iter(entries))
        .filter_map(|(path, entry)| {
            let shared: Vec<Key> = entry.sig().iter().map(key_of).filter(asked).collect();
            (!shared.is_empty()).then(|| (stable(&String::from_utf8_lossy(path)), true, shared))
        })
        .filter(|(key, ..)| !edited.contains(key.as_str()) && !placed.contains(key.as_str()))
        .collect();
    let every = || wanted.union(gone).copied().collect();
    found.extend(placed.difference(&edited).map(|&key| (key.to_owned(), false, every())));
    let mut sharers: FxHashMap<Key, Vec<Sharer>> = FxHashMap::default();
    // Those of `gone` whose groups define names, by which the image tells
    // (a class's constructors): not every object that has one is read.
    let mut names: FxHashSet<Key> = FxHashSet::default();
    for (key, recorded, mut shared) in found {
        shared.retain(|signature| wanted.contains(signature) || !names.contains(signature));
        if shared.is_empty() {
            continue;
        }
        let data = bald_elf_replace_drops::object(shelf, &key).ok_or(UNKNOWN)?;
        for (signature, named) in signatures(&Object::parse_in(par, data, &shelf.copies)?) {
            let signature = name_key(shelf.keys, signature);
            if !shared.contains(&signature) {
                continue;
            }
            if named {
                names.insert(signature);
            }
            if !named || wanted.contains(&signature) {
                sharers.entry(signature).or_default().push(Sharer { key: key.clone(), recorded });
            }
        }
    }
    Ok(sharers)
}
