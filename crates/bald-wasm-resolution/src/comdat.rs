//! Which object keeps each COMDAT group.
use crate::object::{Chunk, ComdatKind, Custom, Object};
use hashbrown::HashSet;

/// Give each group that nobody has yet to the first active object with it.
/// The others discard their copies.
pub fn select_comdats<'a>(objects: &mut [Object<'a>], active: &[bool], selected: &mut HashSet<&'a str>) {
    for (object, &active) in objects.iter_mut().zip(active) {
        if active && !object.comdats.is_empty() {
            select(object, selected);
        }
    }
}

fn select<'a>(object: &mut Object<'a>, selected: &mut HashSet<&'a str>) {
    keep(&mut object.code);
    keep(&mut object.data);
    keep(&mut object.defined_globals);
    for custom in &mut object.custom {
        custom.chunk.discarded = false;
    }
    object.discarded_tags.fill(false);
    let (functions, globals, tags) = (object.imports.len(), object.globals.len(), object.tag_imports.len());
    for group in &object.comdats {
        let discard = object.rejected_comdats.contains(group.name) || !selected.insert(group.name);
        for &(kind, index) in &group.entries {
            let index = index as usize;
            match kind {
                ComdatKind::Data => mark(&mut object.data[index], discard),
                ComdatKind::Function => mark(&mut object.code[index - functions], discard),
                ComdatKind::Global => mark(&mut object.defined_globals[index - globals], discard),
                ComdatKind::Tag => object.discarded_tags[index - tags] = discard,
                ComdatKind::Custom => mark_custom(&mut object.custom, index, discard),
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
fn mark(chunk: &mut Chunk<'_>, discard: bool) {
    (chunk.grouped, chunk.discarded) = (true, discard);
}

/// Linker metadata sections (name, producers, ...) are not input chunks and
/// have nothing to discard.
fn mark_custom(custom: &mut [Custom<'_>], section: usize, discard: bool) {
    if let Some(at) = crate::object::custom_at(custom, section) {
        mark(&mut custom[at].chunk, discard);
    }
}
