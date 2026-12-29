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
        let kept = !object.rejected_comdats.contains(group.name) && selected.insert(group.name);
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
