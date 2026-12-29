//! Which object keeps each COMDAT group.
use crate::object::{Chunk, Comdat, ComdatKind, Custom, Object};
use hashbrown::HashSet;

/// Give each group that nobody has yet to the first active object with it.
/// The others discard their copies.
pub fn select_comdats<'a>(objects: &mut [Object<'a>], active: &[bool], selected: &mut HashSet<&'a str>) {
    for (object, &active) in objects.iter_mut().zip(active) {
        if active && !object.comdats.is_empty() {
            select(&mut object.comdats, &object.rejected_comdats, selected);
            mark_members(object);
        }
    }
}

/// Select again in wasm-ld's parse order, and say whether any object gained
/// or lost a group. Only such objects are marked again.
pub fn reselect_comdats<'a>(
    objects: &mut [Object<'a>],
    active: &[bool],
    parse: &[usize],
    selected: &mut HashSet<&'a str>,
) -> bool {
    let mut changed = false;
    for &index in parse {
        if active[index] {
            changed |= reselect(&mut objects[index], selected);
        }
    }
    changed
}

fn reselect<'a>(object: &mut Object<'a>, selected: &mut HashSet<&'a str>) -> bool {
    let changed = select(&mut object.comdats, &object.rejected_comdats, selected);
    if changed {
        mark_members(object);
    }
    changed
}

/// Decide which of its groups an object keeps, and say whether that is new.
fn select<'a>(groups: &mut [Comdat<'a>], rejected: &HashSet<String>, selected: &mut HashSet<&'a str>) -> bool {
    let mut changed = false;
    for group in groups {
        let kept = !rejected.contains(group.name) && selected.insert(group.name);
        if group.discarded == kept {
            group.discarded = !kept;
            changed = true;
        }
    }
    changed
}

/// Mark what the object discards.
fn mark_members(object: &mut Object<'_>) {
    keep(&mut object.code);
    keep(&mut object.data);
    keep(&mut object.defined_globals);
    for custom in &mut object.custom {
        custom.chunk.discarded = false;
    }
    object.discarded_tags.fill(false);
    let (functions, globals, tags) = (object.imports.len(), object.globals.len(), object.tag_imports.len());
    for group in &object.comdats {
        let kept = !group.discarded;
        for &(kind, index) in &group.entries {
            let index = index as usize;
            match kind {
                ComdatKind::Data => mark(&mut object.data[index], kept),
                ComdatKind::Function => mark(&mut object.code[index - functions], kept),
                ComdatKind::Global => mark(&mut object.defined_globals[index - globals], kept),
                ComdatKind::Tag => object.discarded_tags[index - tags] = !kept,
                ComdatKind::Custom => mark_custom(&mut object.custom, index, kept),
            }
        }
    }
}

fn keep(chunks: &mut [Chunk<'_>]) {
    for chunk in chunks {
        chunk.discarded = false;
    }
}

/// Say of a member of a group whether its object keeps it.
fn mark(chunk: &mut Chunk<'_>, kept: bool) {
    (chunk.grouped, chunk.discarded) = (true, !kept);
}

/// Linker metadata sections (name, producers, ...) are not input chunks and
/// have nothing to discard. The others are in the order of their sections.
fn mark_custom(custom: &mut [Custom<'_>], section: usize, kept: bool) {
    if let Ok(at) = custom.binary_search_by_key(&section, |c| c.section) {
        mark(&mut custom[at].chunk, kept);
    }
}
