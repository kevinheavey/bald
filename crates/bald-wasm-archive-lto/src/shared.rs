//! Preserve a shared definition encountered before a weak regular definition,
//! unless a definition or reference is hidden, or in `-r` output was before
//! symbols merged: such code reaches the symbol at a module-relative address,
//! so the module must keep its own.
use anyhow::Result;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::{Import, Object, Symbol};
use bald_wasm_options::Options;
use hashbrown::HashSet;

/// The names among `candidates` that an active native object or a bitcode
/// input defines or refers to as hidden, or reaches at a module-relative
/// address. LTO's merged symbol can lose the visibility, and so can `-r`'s.
fn module_bound(
    lto: &bald_wasm_lto::lto::Lto<'_>,
    objects: &[Object<'_>],
    active: &[bool],
    candidates: &HashSet<&str>,
) -> HashSet<String> {
    let mut bound: HashSet<String> = (lto.input_symbols().flatten())
        .filter(|(_, flags)| flags & 0x3800 == 0x1000)
        .filter_map(|(name, _)| std::str::from_utf8(name).ok())
        .filter(|name| candidates.contains(name))
        .map(str::to_owned)
        .collect();
    for (object, _) in objects.iter().zip(active).filter(|(_, active)| **active) {
        let mut open = HashSet::new();
        for (si, symbol) in object.symbols.iter().enumerate() {
            if !symbol.local() && candidates.contains(symbol.name) && !bound.contains(symbol.name) {
                if symbol.flags & 4 != 0 {
                    bound.insert(symbol.name.to_owned());
                } else {
                    open.insert(si);
                }
            }
        }
        if !open.is_empty() {
            object.relocations.each_module_relative(|index| {
                if open.remove(&(index as usize)) {
                    bound.insert(object.symbols[index as usize].name.to_owned());
                }
            });
        }
    }
    bound
}

/// The names of the weak bitcode definitions among `shared_weak` (files, the
/// native `objects` first, and their symbols) that yield to a library's.
pub fn bitcode_names(
    lto: &bald_wasm_lto::lto::Lto<'_>,
    objects: &[Object<'_>],
    active: &[bool],
    shared_weak: &[(usize, usize)],
) -> HashSet<String> {
    if shared_weak.is_empty() {
        return HashSet::new();
    }
    let inputs: Vec<_> = lto.input_symbols().collect();
    let mut names: HashSet<String> = (shared_weak.iter())
        .filter_map(|&(file, symbol)| Some(&inputs[file.checked_sub(objects.len())?][symbol]))
        .map(|(name, _)| String::from_utf8_lossy(name).into_owned())
        .collect();
    if names.is_empty() {
        return names;
    }
    let bound = module_bound(lto, objects, active, &names.iter().map(String::as_str).collect());
    names.retain(|name| !bound.contains(name) && !lto.module_bound.contains(name));
    names
}

/// The thread-local names among `candidates` that no active object addresses
/// through the GOT. Without a shared memory a module cannot import them.
fn unimported_tls(objects: &[Object<'_>], active: &[bool], candidates: &HashSet<&str>) -> HashSet<String> {
    let (mut tls, mut imported) = (HashSet::new(), HashSet::new());
    for (object, _) in objects.iter().zip(active).filter(|(_, active)| **active) {
        let candidate =
            |s: &&Symbol<'_>| s.kind == 1 && s.flags & 0x100 != 0 && !s.local() && candidates.contains(s.name);
        let mut names = object.symbols.iter().filter(candidate).map(|s| s.name).peekable();
        if names.peek().is_some() {
            tls.extend(names);
            object.relocations.each_got(|index| {
                if let Some(symbol) = object.symbols.get(index as usize).filter(candidate) {
                    imported.insert(symbol.name);
                }
            });
        }
    }
    tls.difference(&imported).map(|&name| name.to_owned()).collect()
}

pub fn resolve<'a>(
    opts: &Options,
    lto: &bald_wasm_lto::lto::Lto<'_>,
    objects: &mut Vec<Object<'a>>,
    active: &mut Vec<bool>,
    defs: &mut Definitions<'a>,
) -> Result<()> {
    let mut imports = Vec::new();
    let candidates: HashSet<&str> = (objects.iter().zip(&*active))
        .filter(|(_, active)| **active)
        .flat_map(|(object, _)| object.shared_weak.iter().map(|&si| object.symbols[si].name))
        .collect();
    if candidates.is_empty() {
        return Ok(());
    }
    let mut bound = module_bound(lto, objects, active, &candidates);
    if !opts.shared_memory() {
        bound.extend(unimported_tls(objects, active, &candidates));
    }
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
            if defs.get(symbol.name) != Some(&(oi, si)) || !symbol.weak() || bound.contains(symbol.name) {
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
