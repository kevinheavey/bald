//! A weak definition that comes back into use from an unchanged object, though the link prefers another object's.
//!
//! The image has neither: nothing used the name. The scan that brings the object back picks the right one of a name that
//! something newly uses, but the object can use its own copy of a further name.
pub mod merged;
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::stable;
use bald_elf_replace_same_copies as same;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Fail if an object that is not in `changed` defines one of `revived` strongly, or weakly ahead of the object that got
/// it back. Another copy of the same group does no harm if it is the same.
pub fn check(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    revived: &[(&[u8], usize, bool)],
) -> Result<(), String> {
    if revived.is_empty() {
        return Ok(());
    }
    let held = image.globals(par, &revived.iter().map(|&(name, ..)| name).collect());
    let absent: Vec<_> = revived.iter().filter(|(name, ..)| !held.contains_key(*name)).collect();
    if absent.is_empty() {
        return Ok(());
    }
    let hashed: FxHashMap<u64, &(&[u8], usize, bool)> =
        absent.iter().map(|&of| (bald_input_name::name_confirm(shelf.keys, of.0), of)).collect();
    let order = bald_elf_replace_input_order::Order::new(par, shelf);
    let own: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let fail = |name: &[u8]| {
        let name = String::from_utf8_lossy(name);
        Err(format!("{name} comes back into use, and a definition that wins over it may not be in the image"))
    };
    let same = |path: &str, name: &[u8], at: usize| {
        let other = bald_elf_replace_drops::object(shelf, path).and_then(|data| Object::parse(par, data).ok());
        other.is_some_and(|other| {
            same::definition(par, &same::Copies::of(&changed[at].object), &same::Copies::of(&other), name)
        })
    };
    let placed = shelf.state.iter().flat_map(|state| &state.objects);
    let mut newer: FxHashSet<&str> = FxHashSet::default();
    for object in placed.filter(|object| !own.contains(object.key.as_str())) {
        newer.insert(&object.key);
        // Its record does not say which of these are weak.
        let spare: FxHashSet<&[u8]> = object.spare.iter().map(Vec::as_slice).collect();
        let first = |at: usize| order.before(&changed[at].key, &object.key) == Some(true);
        let harmless = |name, at, group| group && (first(at) || same(&object.key, name, at));
        let lost = absent.iter().find(|&&&(name, at, group)| spare.contains(name) && !harmless(name, at, group));
        if let Some((name, ..)) = lost {
            return fail(name);
        }
    }
    let entries: Vec<_> = shelf.loaded.index.iter().collect();
    let others: Vec<(&str, &[u8], usize, bool, bool)> = (par.into_iter(entries))
        .flat_map_iter(|(key, entry)| {
            let defined = entry.meta().iter().filter(|m| m.flags & (1 << 20 | GsymMeta::REPLACE_FULL_LINK) != 0);
            let found = defined.filter_map(|m| {
                let &&(name, at, group) = hashed.get(&m.c)?;
                let (weak, copy) = (m.flags & 1 << 19 != 0, m.flags & GsymMeta::GROUPED_DEFINITION != 0);
                Some((name, at, !weak && !copy, group))
            });
            let key = std::str::from_utf8(key).unwrap_or_default();
            found.map(move |(name, at, strong, group)| (key, name, at, strong, group)).collect::<Vec<_>>()
        })
        .collect();
    // Of the copies of a group, only the first can win.
    let mut first: FxHashMap<&[u8], (&str, usize)> = FxHashMap::default();
    for &(path, name, at, strong, group) in &others {
        let key = stable(path);
        if own.contains(key.as_str()) || newer.contains(key.as_str()) {
            continue;
        }
        if !strong && order.before(&changed[at].key, &key) == Some(true) {
            continue;
        }
        if strong || !group {
            return fail(name);
        }
        let earliest = first.entry(name).or_insert((path, at));
        match order.before(&stable(earliest.0), &key) {
            _ if earliest.0 == path => {}
            Some(true) => {}
            Some(false) => earliest.0 = path,
            None => return fail(name),
        }
    }
    let differs = first.iter().find(|&(name, &(path, at))| !same(path, name, at));
    differs.map_or(Ok(()), |(name, _)| fail(name))
}
