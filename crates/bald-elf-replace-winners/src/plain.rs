//! Weak definitions that compete with those of another object. If the link collected all of them, the image does not say
//! which would win when an edit has a use of the name again.
use super::{Key, defines, key_of};
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::stable;
use bald_elf_replace_same_copies as same;
use bald_elf_types::{SHF_ALLOC, STB_LOCAL, STB_WEAK};
use bald_input_cache_format::EntryView;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const RIVAL: &str = "an object that the link collected defines a name that a changed one defines weakly";

/// Fail if an edited object defines weakly a name that the image lacks, an object that the patch lays out refers to it
/// (which can be an unchanged one, whose function is used again), and an unchanged object defines it too. Also if an object
/// that is laid out whole can have such code for another reason: a later edit would find it under the name. A strong
/// definition or an earlier one wins over the edited object's. Another copy of the same group does no harm if it is the
/// same, or if its place is looked at.
pub(super) fn settle(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
) -> Result<(), String> {
    let whole = || changed.iter().filter(|c| c.old.present.is_none());
    let edited = |c: &Changed<'_>| c.old.present.is_none() && c.old.was.is_none();
    let weak =
        |c: &Changed<'_>, i: usize| c.object.symbols[i].binding() == STB_WEAK && c.object.symbols[i].in_section();
    let mut names: FxHashSet<&[u8]> = FxHashSet::default();
    for c in whole() {
        names.extend((0..c.object.symbols.len()).filter(|&i| weak(c, i)).map(|i| c.object.symbol_name(i)));
    }
    if names.is_empty() {
        return Ok(());
    }
    let held = image.globals(par, &names);
    names.retain(|name| !held.contains_key(*name));
    if names.is_empty() {
        return Ok(());
    }
    let mut own: FxHashSet<&[u8]> = FxHashSet::default();
    for c in whole().filter(|c| edited(c)) {
        own.extend((0..c.object.symbols.len()).filter(|&i| weak(c, i)).map(|i| c.object.symbol_name(i)));
    }
    // Whether an edited object refers to it.
    let mut used: FxHashMap<&[u8], bool> = FxHashMap::default();
    for c in changed.iter().filter(|_| own.iter().any(|name| names.contains(name))) {
        for section in 0..c.object.elf.sections.len() {
            let relocations = c.object.relocations_of(par, section);
            let symbols = relocations.iter().map(|rela| rela.sym as usize);
            let global = symbols.filter(|&i| c.object.symbols.get(i).is_some_and(|s| s.binding() != STB_LOCAL));
            for name in global.map(|i| c.object.symbol_name(i)) {
                if names.contains(name) && own.contains(name) {
                    *used.entry(name).or_default() |= edited(c);
                }
            }
        }
    }
    // An object that is laid out again unchanged has such code too, of a definition that lost.
    for c in
        whole().filter(|c| (0..c.object.symbols.len()).any(|i| weak(c, i) && names.contains(c.object.symbol_name(i))))
    {
        let sections = kept_otherwise(par, &c.object);
        let kept = |i: &usize| weak(c, *i) && sections.contains(&(c.object.symbols[*i].shndx as usize));
        let kept = (0..c.object.symbols.len()).filter(kept).filter_map(|i| names.get(c.object.symbol_name(i)));
        used.extend(kept.map(|name| (*name, true)));
    }
    if used.is_empty() {
        return Ok(());
    }
    // The unchanged objects that define one of the names, by their keys.
    let mut known: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let mut rivals: Vec<&str> = Vec::new();
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        let mut defined = object.names.iter().map(|name| &name.name).chain(&object.spare);
        if known.insert(&object.key) && defined.any(|name| used.contains_key(name.as_slice())) {
            rivals.push(&object.key);
        }
    }
    let hashed: FxHashSet<Key> = used.keys().map(|name| bald_input_name::name_key(shelf.keys, name)).collect();
    let entries: Vec<_> = shelf.loaded.index.iter().collect();
    let defining =
        |entry: &EntryView<'_>| entry.meta().iter().filter(defines).any(|meta| hashed.contains(&key_of(meta)));
    let recorded: Vec<&[u8]> = par.iter(&entries).filter(|(_, entry)| defining(entry)).map(|&(&key, _)| key).collect();
    let recorded = recorded.into_iter().filter_map(|key| std::str::from_utf8(key).ok());
    rivals.extend(recorded.filter(|key| !known.contains(stable(key).as_str())));
    // (Reading more costs as much as the full link.)
    if rivals.len() > 64 {
        return Err(RIVAL.into());
    }
    for key in rivals {
        let there = bald_elf_replace_drops::object(shelf, key).ok_or(RIVAL)?;
        let there = Object::parse(par, there)?;
        for (i, symbol) in there.symbols.iter().enumerate() {
            let name = there.symbol_name(i);
            let Some(&edits) = used.get(name).filter(|_| symbol.binding() != STB_LOCAL && symbol.in_section()) else {
                continue;
            };
            let mut mine = whole().map(|c| &c.object).filter(|object| {
                let mut globals = object.symbols.iter().enumerate();
                globals.any(|(i, s)| s.binding() != STB_LOCAL && s.in_section() && object.symbol_name(i) == name)
            });
            // The first copy of a group is found for what an edited object refers to (`overtaken`).
            let settled = |object: &Object<'_>| match edits {
                true => same::grouped(object, &there, name),
                false => same::definition(par, &same::Copies::of(object), &same::Copies::of(&there), name),
            };
            if !mine.all(settled) {
                return Err(RIVAL.into());
            }
        }
    }
    Ok(())
}

/// The sections of an object that can stay though nothing uses one of the global names there: another one of its loaded
/// sections refers to it by a local symbol, or it has more global names. (Unwind records and debug information keep nothing.)
fn kept_otherwise(par: &bald_par::Par, object: &Object<'_>) -> FxHashSet<usize> {
    let mut sections = FxHashSet::default();
    let loaded = |&i: &usize| object.elf.sections[i].flags & SHF_ALLOC != 0 && object.section_name(i) != b".eh_frame";
    for from in (0..object.elf.sections.len()).filter(loaded) {
        for rela in object.relocations_of(par, from).iter() {
            let local = object.symbols.get(rela.sym as usize).filter(|s| s.binding() == STB_LOCAL && s.in_section());
            sections.extend(local.map(|symbol| symbol.shndx as usize).filter(|&to| to != from));
        }
    }
    let mut named = FxHashSet::default();
    for symbol in object.symbols.iter().filter(|symbol| symbol.binding() != STB_LOCAL && symbol.in_section()) {
        if !named.insert(symbol.shndx) {
            sections.insert(symbol.shndx as usize);
        }
    }
    sections
}
