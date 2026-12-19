use bald_wasm_object::object::ComdatKind;
use bald_wasm_object::object::{Import, Object};

/// Discover and apply only the missing symbols of this object's losing
/// groups. No outside caller can supply arbitrary symbol positions.
#[inline]
pub(crate) fn normalize<'a>(
    object: &mut Object<'a>,
    defs: &bald_wasm_definitions::definitions::Definitions<'_>,
    mut function: impl FnMut(&'a str, usize),
) {
    let mut missing = Vec::new();
    let lost_group = object.comdats.iter().any(|g| object.comdat_discarded(g) == Some(true));
    for (si, s) in object.symbols.iter().enumerate() {
        // A losing group can have names absent from its winner. Only
        // those non-locals need new declarations, with the same binding.
        if lost_group && !s.local() && object.discarded(s) && !defs.contains_key(s.name) {
            missing.push(si);
        } else if s.kind != 0 || !s.undefined() || s.local() || defs.contains_key(s.name) {
            continue;
        }
        if s.kind == 0 {
            function(s.name, si);
        }
    }
    if !missing.is_empty() {
        declare(object, &missing);
    }
}
/// Replace discarded definitions by imports. Relocations, constructors
/// and elements refer to symbol slots, which stay put. Raw indices in
/// initializers, exports and names must follow the expanded import prefix.
pub(crate) fn declare(object: &mut Object<'_>, missing: &[usize]) {
    let before = [object.imports.len(), 0, object.globals.len(), 0, object.tag_imports.len()];
    let mut moved = hashbrown::HashMap::new();
    for &si in missing {
        let s = &mut object.symbols[si];
        s.flags = (s.flags & (3 | 0x100)) | 0x10;
        if s.kind == 1 {
            s.index = 0;
            s.size = 0;
            s.offset = 0;
            continue;
        }
        let index = s.index as usize - before[s.kind as usize];
        let (imports, ty) = match s.kind {
            0 => (&mut object.imports, object.functions[index]),
            2 => (&mut object.globals, object.global_types[index]),
            4 => (&mut object.tag_imports, object.tags[index]),
            _ => unreachable!(),
        };
        moved.entry((s.kind, s.index)).or_insert(imports.len() as u32);
        s.index = imports.len() as u32;
        imports.push(Import { module: "env", name: s.name, ty });
    }
    if moved.is_empty() {
        return;
    }
    let after = [object.imports.len(), 0, object.globals.len(), 0, object.tag_imports.len()];
    let shift = |kind: u8, index: u32| {
        let k = kind as usize;
        if index as usize >= before[k] { index + (after[k] - before[k]) as u32 } else { index }
    };
    for s in &mut object.symbols {
        if !s.undefined() && matches!(s.kind, 0 | 2 | 4) {
            s.index = shift(s.kind, s.index);
        }
    }
    let remap = |kind, index| moved.get(&(kind, index)).copied().unwrap_or_else(|| shift(kind, index));
    for r in object.global_refs.iter_mut().flatten().filter(|r| matches!(r.kind, 0 | 2)) {
        r.index = remap(r.kind, r.index);
    }
    object.initializer_symbols.take();
    // A losing body takes its export_name with it: wasm-ld exports the
    // prevailing function under that function's own name only.
    object.exports.retain(|&(_, index)| !moved.contains_key(&(0, index)));
    for (_, index) in &mut object.exports {
        *index = shift(0, *index);
    }
    for (kind, index) in object.comdats.iter_mut().flat_map(|g| &mut g.entries) {
        match *kind {
            ComdatKind::Function => *index = shift(0, *index),
            ComdatKind::Global => *index = shift(2, *index),
            ComdatKind::Tag => *index = shift(4, *index),
            ComdatKind::Data | ComdatKind::Custom => {}
        }
    }
    if !object.debug_names.is_empty() {
        let mut names = bald_wasm_binary::debug_names::DebugNamesBuilder::default();
        // A sparse name table can have millions of unnamed data segments.
        // Reindex the stored names only. Data indices have no import prefix.
        bald_wasm_binary::debug_names::visit(&object.debug_names, |(subsection, index), name| {
            let index = match subsection {
                1 => remap(0, index),
                7 => remap(2, index),
                _ => index,
            };
            names.insert((subsection, index), name);
        });
        object.debug_names = names.finish();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_wasm_object::object::{Chunk, Comdat, Symbol};
    #[test]
    fn losing_functions_become_imports_without_losing_data_names() {
        let mut object = Object::default();
        let mut chunk = Chunk::new(&[], 0);
        chunk.discarded = true;
        object.code.push(chunk);
        object.functions.push(0);
        object.data.push(Chunk::new(&[], 0));
        object.comdats.push(Comdat { name: "group", entries: vec![(ComdatKind::Function, 0)] });
        for (name, flags) in [("lost", 0), ("local", 2), ("resolved", 0)] {
            object.symbols.push(Symbol { name, flags, kind: 0, index: 0, size: 0, offset: 0, alignment: 0 });
        }
        let mut names = bald_wasm_binary::debug_names::DebugNamesBuilder::default();
        names.insert((1, 0), "f");
        names.insert((9, 0), "data");
        object.debug_names = names.finish();
        let mut defs = bald_wasm_definitions::definitions::Definitions::new();
        defs.insert("resolved", (1, 0));
        let mut functions = vec![];
        normalize(&mut object, &defs, |name, si| functions.push((name, si)));
        assert_eq!(functions, [("lost", 0)]);
        assert_eq!(object.imports.len(), 1);
        assert!(object.symbols[0].undefined());
        assert!(object.symbols[1..].iter().all(|s| !s.undefined() && s.index == 1));
        assert_eq!(object.comdats[0].entries, [(ComdatKind::Function, 1)]);
        assert_eq!(object.debug_names[&(1, 0)], "f");
        assert_eq!(object.debug_names[&(9, 0)], "data");
    }
}
