//! Preserve a shared definition encountered before a weak regular definition,
//! unless one is hidden: code reaches that one at a module-relative address.
use anyhow::Result;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::{Import, Object};
use hashbrown::HashSet;

/// The names of the weak bitcode definitions among `shared_weak` (files, the
/// native `objects` first, and their symbols) that yield to a library's.
pub fn bitcode_names(
    lto: &bald_wasm_lto::lto::Lto<'_>,
    objects: usize,
    shared_weak: &[(usize, usize)],
) -> HashSet<String> {
    if shared_weak.is_empty() {
        return HashSet::new();
    }
    let inputs: Vec<_> = lto.input_symbols().collect();
    let symbols = || {
        (shared_weak.iter())
            .filter_map(|&(file, symbol)| Some(&inputs[file.checked_sub(objects)?][symbol]))
            .map(|(name, flags)| (String::from_utf8_lossy(name), flags))
    };
    let mut names: HashSet<String> = symbols().map(|(name, _)| name.into_owned()).collect();
    for (name, _) in symbols().filter(|(_, flags)| **flags & 0x3800 == 0x1000) {
        names.remove(name.as_ref());
    }
    names
}

pub fn resolve<'a>(objects: &mut Vec<Object<'a>>, active: &mut Vec<bool>, defs: &mut Definitions<'a>) -> Result<()> {
    let mut imports = Vec::new();
    let hidden: HashSet<&str> = (objects.iter().zip(&*active))
        .filter(|(_, active)| **active)
        .flat_map(|(object, _)| object.shared_weak.iter().map(|&si| &object.symbols[si]))
        .filter(|symbol| symbol.flags & 4 != 0)
        .map(|symbol| symbol.name)
        .collect();
    for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        if object.shared_weak.is_empty() {
            continue;
        }
        let mut proxy = Object {
            name: "<shared definitions>".into(),
            memory64: object.memory64,
            type_info: object.type_info.clone(),
            ..Object::default()
        };
        for &si in &object.shared_weak {
            let symbol = &object.symbols[si];
            if defs.get(symbol.name) != Some(&(oi, si)) || !symbol.weak() || hidden.contains(symbol.name) {
                continue;
            }
            let mut imported = symbol.clone();
            imported.flags = 0x10 | (symbol.flags & 0x100);
            imported.index = if symbol.kind == 0 {
                let index = proxy.imports.len() as u32;
                proxy.imports.push(Import {
                    module: "env",
                    name: symbol.name,
                    ty: bald_wasm_resolution::link::function_type_index(objects, (oi, si))?,
                });
                index
            } else {
                0
            };
            defs.insert(symbol.name, (objects.len() + imports.len(), proxy.symbols.len()));
            proxy.symbols.push(imported);
        }
        if !proxy.symbols.is_empty() {
            imports.push(proxy);
        }
    }
    active.resize(active.len() + imports.len(), true);
    objects.extend(imports);
    Ok(())
}
