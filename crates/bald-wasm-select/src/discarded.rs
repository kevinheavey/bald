use crate::object::{Import, Object};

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
    for (_, index) in &mut object.exports {
        *index = remap(0, *index);
    }
    for (kind, index) in object.comdats.iter_mut().flat_map(|g| &mut g.entries) {
        match *kind {
            1 => *index = shift(0, *index),
            2 => *index = shift(2, *index),
            3 => *index = shift(4, *index),
            _ => {}
        }
    }
    if !object.debug_names.is_empty() {
        let mut names = bald_wasm_binary::debug_names::DebugNamesBuilder::default();
        for (kind, subsection, count) in [(0, 1, object.functions.len()), (2, 7, object.global_types.len())] {
            for index in 0..(before[kind as usize] + count) as u32 {
                if let Some(&name) = object.debug_names.get(&(subsection, index)) {
                    names.insert((subsection, remap(kind, index)), name);
                }
            }
        }
        object.debug_names = names.finish();
    }
}
