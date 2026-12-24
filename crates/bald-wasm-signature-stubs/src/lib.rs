//! Function signature mismatches in a wasm link: import signatures chosen
//! as wasm-ld types them, and trapping stubs for calls of another type.
mod discarded;

use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::{Chunk, Object, Symbol, TRAP_BODY};
use bald_wasm_resolution::link::{encounter, function_type_index, resolve, same_function_type, signature_mismatch};
use bald_wasm_types::types::InputTypes;
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;

pub fn function_signature_is(objects: &[Object<'_>], r: Ref, params: &[u32]) -> Result<bool> {
    let ty = objects[r.0].type_info.function(function_type_index(objects, r)?)?;
    Ok(ty.params() == params && ty.results().is_empty())
}
// An unresolved function's direct calls determine its import signature.
// Address-only declarations can use that signature too, without changing the
// independent call_indirect types at their use sites. Normalize the input import
// types so final and partial output share the existing import/resolution paths.
// `shared` gives the type of a function a shared library defines: wasm-ld
// checks only direct calls against it, and imports the function with it.
pub fn normalize_import_signatures<'t, 'a>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    objects: &mut [Object<'a>],
    active: &[bool],
    defs: &Definitions<'_>,
    shared: impl Fn(&str) -> Option<(&'t InputTypes, u32)>,
) -> Result<()> {
    let functions = |(object, &active): (&mut Object<'a>, &bool)| {
        let mut functions = Vec::new();
        if active {
            crate::discarded::normalize(object, defs, |name, si| functions.push((name, si)));
        }
        functions
    };
    let functions: Vec<Vec<(&'a str, usize)>> = match pool {
        Some(pool) => par.install_in(pool, |par| {
            use rayon::prelude::*;
            par.iter_mut(objects).zip(active).map(functions).collect()
        }),
        None => objects.iter_mut().zip(active).map(functions).collect(),
    };
    let mut groups = HashMap::<&'a str, Vec<Ref>>::new();
    for (oi, functions) in functions.into_iter().enumerate() {
        for (name, si) in functions {
            groups.entry(name).or_default().push((oi, si));
        }
    }
    let mut retyped = Retyped::default();
    let mut changes = Vec::new();
    let mut respelled = Vec::new();
    let mut library_types = Vec::new();
    for (name, refs) in &mut groups {
        if let Some((types, ty)) = shared(name) {
            for &r in refs.iter().filter(|r| !objects[r.0].is_called_directly(r.1)) {
                if !types.equivalent(ty, &objects[r.0].type_info, function_type_index(objects, r)?) {
                    library_types.push((r, types, ty));
                }
            }
        }
        if refs.iter().all(|&r| same_function_type(objects, r, refs[0]).unwrap_or(false)) {
            continue;
        }
        // wasm-ld meets references in its encounter order, not the listed
        // one: a member extracted mid-parse is listed before its extractor.
        refs.sort_by_cached_key(|&r| encounter(objects, r));
        // wasm-ld meets an IR reference as a call: LTO's code, which comes
        // last, cannot retype what native declarations typed.
        let ir = refs.iter().any(|&(oi, _)| objects[oi].name.starts_with("<LTO object "));
        let native = |&&(oi, _): &&Ref| !ir || !objects[oi].name.starts_with("<LTO object ");
        let call = refs.iter().filter(native).copied().find(|&(oi, si)| objects[oi].is_called_directly(si));
        let selected = call.or_else(|| refs.iter().find(native).copied()).unwrap_or(refs[0]);
        // As in wasm-ld, a direct call of another type replaces an undefined
        // function only named by address so far, import name and module too.
        if !same_function_type(objects, refs[0], selected)? && !ir {
            respelled.extend(refs.iter().take_while(|&&r| r != selected).map(|&r| (r, selected)));
        }
        for &r in refs.iter() {
            if !objects[r.0].is_called_directly(r.1) && !same_function_type(objects, r, selected)? {
                changes.push((r, selected));
            }
        }
    }
    drop(groups);
    // replaceSym builds a new UndefinedFunction from the call's flags: its
    // binding, visibility and explicit name replace those of the
    // declarations met before it, as its import spelling does.
    const REPLACED: u32 = 0x01 | 0x04 | 0x40;
    for ((oi, si), (so, ss)) in respelled {
        let source = &objects[so].symbols[ss];
        let (flags, import) = (source.flags & REPLACED, objects[so].imports[source.index as usize].clone());
        let symbol = &mut objects[oi].symbols[si];
        symbol.flags = symbol.flags & !REPLACED | flags;
        let index = symbol.index as usize;
        let target = &mut objects[oi].imports[index];
        (target.module, target.name) = (import.module, import.name);
    }
    // Library types come last: a call of another type fails later.
    for ((oi, si), selected) in changes {
        let source = &objects[selected.0];
        let source_ty = source.imports[source.symbols[selected.1].index as usize].ty;
        if let Ok([object, source]) = objects.get_disjoint_mut([oi, selected.0]) {
            retyped.retype(oi, object, si, &source.type_info, source_ty)?;
        } else {
            let object = &mut objects[oi];
            object.imports[object.symbols[si].index as usize].ty = source_ty;
        }
    }
    for ((oi, si), types, ty) in library_types {
        retyped.retype(oi, &mut objects[oi], si, types, ty)?;
    }
    Ok(())
}
/// For each object with retyped imports, by index: how many of its types are
/// here, and the first index of each plain one.
#[derive(Default)]
struct Retyped(HashMap<usize, (u32, HashMap<Vec<u8>, u32>)>);

impl Retyped {
    /// Give the import behind symbol `si` of `object`, object `oi`, the type
    /// `ty` of `types`.
    fn retype(&mut self, oi: usize, object: &mut Object<'_>, si: usize, types: &InputTypes, ty: u32) -> Result<()> {
        let base = object.type_info.len() as u32;
        let existing = match types.plain(ty) {
            Some(plain) => {
                let (seen, indices) = self.0.entry(oi).or_default();
                for i in std::mem::replace(seen, base)..base {
                    if let Some(shape) = object.type_info.plain(i) {
                        indices.entry_ref(shape).or_insert(i);
                    }
                }
                indices.get(plain).copied()
            }
            None => (0..base).find(|&i| object.type_info.equivalent(i, types, ty)),
        };
        let ty = match existing {
            Some(existing) => existing,
            None => {
                object.type_info.read(&types.shifted_section(base)?)?;
                base + ty
            }
        };
        object.imports[object.symbols[si].index as usize].ty = ty;
        Ok(())
    }
}
pub fn recover_signature_mismatches<'a>(
    objects: &mut [Object<'a>],
    active: &[bool],
    defs: &Definitions<'_>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    storage: &'a bald_input_storage::LinkStorage,
    // The resolution cache to update, and the explicitly resolved aliases.
    (cache, aliases): (Option<&bald_wasm_values::values::ResolutionCache>, Option<&[Ref]>),
    ir_references: &HashMap<String, usize>,
) -> Result<HashSet<Ref>> {
    let mut mismatched_declarations = Vec::new();
    // Names IR refers to with an address-only reference of another type than
    // their definition: IR's untyped call may have left that reference on a
    // trapping symbol.
    let mut ir_retyped = Vec::new();
    // wasm-ld warns once for each signature the name is called with, naming
    // the first object that calls it so.
    let mut warned: HashMap<&str, Vec<Ref>> = HashMap::new();
    // Parallel prefill already identified every nonidentity resolution.
    // Use separate iteration paths so small/serial links keep their direct
    // object/symbol scan without a chained optional iterator on each symbol.
    let mut inspect = |i: usize, si: usize, o: &Object<'_>, s: &Symbol<'_>| -> Result<()> {
        let compute = || resolve(objects, defs, (i, si));
        let target = cache.map_or_else(compute, |cache| cache.resolve((i, si), compute));
        // A definition resolved to itself cannot have a different
        // signature. Input parsing already checked its type/index.
        if target == (i, si) {
            return Ok(());
        }
        let other = &objects[target.0].symbols[target.1];
        if s.kind != other.kind {
            return Err(bald_wasm_resolution::link::kind_mismatch(objects, (i, si), target));
        }
        bald_wasm_resolution::link::check_data_tls(objects, (i, si), target)?;
        if s.kind == 0 && !same_function_type(objects, (i, si), target)? {
            // --wrap renames the wrapped definition, whose body its __real_
            // alias keeps, after the wrapper; its signature can differ. Its
            // own object's direct calls, now to the wrapper, get a trapping
            // stub like any other mismatched call, where wasm-ld writes a
            // call that does not validate (LLD #242316).
            let wrapped = !s.undefined() && s.name.starts_with("__wrap_");
            // A copy in a losing COMDAT group is, as in wasm-ld, a reference
            // to the kept copy: C++ does not mangle return types, so inline
            // functions from skewed headers can disagree. Its direct calls
            // get the usual trapping stub.
            let reference = s.undefined() || o.discarded(s);
            // An address-only reference takes the type of the import it
            // binds to, as in wasm-ld (a missing --wrap wrapper, say).
            let called = o.is_called_directly(si);
            ensure!(
                wrapped || (reference && (!other.undefined() || (s.undefined() && !called))),
                "function signature mismatch for {}",
                s.name
            );
            if !called {
                if s.undefined() && !ir_references.is_empty() && ir_references.contains_key(s.name) {
                    ir_retyped.push((i, si));
                }
                return Ok(());
            }
            let warned = warned.entry(objects[i].symbols[si].name).or_default();
            if !warned.iter().any(|&r| same_function_type(objects, r, (i, si)).unwrap_or(false)) {
                warned.push((i, si));
                let message = signature_mismatch(objects, s.name, (i, si), target)?;
                diagnostics.warn(format_args!("{message}"));
            }
            mismatched_declarations.push((i, si));
        }
        Ok(())
    };
    match aliases {
        Some(aliases) => {
            for &(i, si) in aliases {
                let object = &objects[i];
                let symbol = &object.symbols[si];
                if !symbol.local() {
                    inspect(i, si, object, symbol)?;
                }
            }
        }
        None => {
            for (i, object) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
                for (si, symbol) in object.symbols.iter().enumerate().filter(|(_, symbol)| !symbol.local()) {
                    inspect(i, si, object, symbol)?;
                }
            }
        }
    }
    // wasm-ld binds a reference to the symbol its name has when it meets the
    // reference. Before a definition that is the undefined symbol, typed by
    // the first reference and retyped by a direct call of another type while
    // nothing has called it (SymbolTable.cpp addUndefinedFunction). IR's
    // references, met where their bitcode is, call it without typing it. A
    // definition of another type than a called symbol becomes a new variant,
    // and the references already met, address-only ones too, keep the
    // trapping one (addDefinedFunction, handleSymbolVariants).
    let mut names: HashMap<&str, Vec<Ref>> = (mismatched_declarations.iter().chain(&ir_retyped))
        .map(|&(i, si)| (objects[i].symbols[si].name, Vec::new()))
        .collect();
    if !names.is_empty() {
        for (i, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
            for (si, s) in o.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0 && !s.local()) {
                if let Some(symbols) = names.get_mut(s.name) {
                    symbols.push((i, si));
                }
            }
        }
    }
    for (name, symbols) in names {
        let ir = ir_references.get(name).map(|&p| (p, std::cmp::Reverse(usize::MAX), 0));
        let (mut definition, mut refs, mut compiled) = (None, Vec::new(), false);
        for (i, si) in symbols {
            let (o, s) = (&objects[i], &objects[i].symbols[si]);
            let key = encounter(objects, (i, si));
            if !s.undefined() && !o.discarded(s) {
                compiled |= o.name.starts_with("<LTO object ");
                definition = definition.min(Some((key, (i, si)))).or(Some((key, (i, si))));
            } else if s.undefined() && !(ir.is_some() && o.name.starts_with("<LTO object ")) {
                refs.push((key, (i, si)));
            }
        }
        // A compiled definition is the IR one that prevailed, met where its
        // bitcode is, not where LTO's object is: native definitions met after
        // it bound to it whatever their type, and the variant pass (see
        // `variants::ir_mismatches`) already bound every native reference.
        let Some((first, d)) = definition.filter(|_| !compiled) else { continue };
        refs.sort_unstable();
        let (mut ty, mut called) = (None::<Ref>, false);
        for &(key, r) in refs.iter().take_while(|(key, _)| *key < first) {
            called |= ir.is_some_and(|ir| ir < key);
            // The reference that extracted the definition met a lazy symbol:
            // it neither types nor calls it.
            if objects[r.0].suspensions.iter().any(|&(trigger, _)| trigger == r.1) {
                continue;
            }
            let direct = objects[r.0].is_called_directly(r.1);
            match ty {
                Some(t) if !(direct && !called && !same_function_type(objects, t, r)?) => {}
                _ => ty = Some(r),
            }
            called |= direct;
        }
        called |= ir.is_some_and(|ir| ir < first);
        let Some(ty) = ty.filter(|_| called) else { continue };
        if !same_function_type(objects, ty, d)? {
            for &(_, r) in refs.iter().take_while(|(key, _)| *key < first) {
                if !objects[r.0].is_called_directly(r.1) {
                    mismatched_declarations.push(r);
                }
            }
        }
    }
    mismatched_declarations.sort_unstable();
    mismatched_declarations.dedup();
    // Keep each declaration's type and symbol index, replacing its resolution
    // with a local function. Existing GC, tables, GOT, compression and relocation
    // handling then treat the stub like any other defined function.
    let signature_stubs: HashSet<_> = mismatched_declarations.iter().copied().collect();
    for r in mismatched_declarations {
        make_signature_stub(objects, r, storage)?;
        if let Some(cache) = cache {
            cache.set(r, r);
        }
    }
    Ok(signature_stubs)
}

/// A definition met while an IR definition held the name untyped binds to it
/// whatever its type, as in wasm-ld: one of another type becomes a reference.
pub fn declare_absorbed_definitions(objects: &mut [Object<'_>], selected: Ref, refs: &[Ref]) -> Result<()> {
    let mut absorbed: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &(oi, si) in refs {
        let s = &objects[oi].symbols[si];
        if (oi, si) != selected && !s.undefined() && !same_function_type(objects, (oi, si), selected)? {
            absorbed.entry(oi).or_default().push(si);
        }
    }
    for (oi, symbols) in absorbed {
        crate::discarded::declare(&mut objects[oi], &symbols);
    }
    Ok(())
}

/// wasm-ld's --wrap moves only the references bound to the symbol that holds
/// the name when the wraps are added (Driver.cpp addWrappedSymbols and
/// wrapSymbols). A direct call of another type than the definition met that
/// symbol as a variant of its own (SymbolTable.cpp addUndefinedFunction and
/// addDefinedFunction, getFunctionVariant), which handleSymbolVariants made a
/// trap before the wrap: it reaches neither the wrapper nor an import of it.
/// Only a call that met the name lazy (the reference that extracted the
/// definition, or a weak one before it) was bound to the definition unchecked
/// and moves; with no wrapper defined to take it, wasm-ld writes a call that
/// does not validate, so it traps here as such calls do elsewhere.
pub fn stub_unwrapped_variants<'a>(
    objects: &mut [Object<'a>],
    active: &[bool],
    defs: &Definitions<'a>,
    wrapped: &[&str],
    diagnostics: &bald_args_diagnostics::Diagnostics,
    storage: &'a bald_input_storage::LinkStorage,
    definition_stubs: &mut HashSet<Ref>,
) -> Result<()> {
    // Each wrapped function name's definition, and whether a wrapper is defined.
    let mut definitions = HashMap::new();
    for &name in wrapped {
        let Some(&definition) = defs.get(name) else { continue };
        let d = &objects[definition.0].symbols[definition.1];
        if d.kind == 0 && !d.undefined() {
            let wrapper = defs.get(&format!("__wrap_{name}")).copied();
            let wrapper_defined = wrapper.is_some_and(|(o, s)| !objects[o].symbols[s].undefined());
            definitions.insert(name, (definition, encounter(objects, definition), wrapper_defined));
        }
    }
    if definitions.is_empty() {
        return Ok(());
    }
    let mut stubs = Vec::new();
    for (oi, o) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if s.kind != 0 || !s.undefined() || s.local() || !o.is_called_directly(si) {
                continue;
            }
            let Some(&(definition, defined_at, wrapper_defined)) = definitions.get(s.name) else { continue };
            if same_function_type(objects, (oi, si), definition)? {
                continue;
            }
            let lazy = encounter(objects, (oi, si)) < defined_at
                && (s.weak() || o.suspensions.iter().any(|&(trigger, _)| trigger == si));
            if !(lazy && wrapper_defined) {
                stubs.push(((oi, si), definition));
            }
        }
    }
    // wasm-ld warns once for each variant, that is each name and signature.
    // Stubs keep their type but not their name, so the warned keep theirs.
    let mut warned: HashMap<&str, Vec<Ref>> = HashMap::new();
    for (r, definition) in stubs {
        let name = objects[r.0].symbols[r.1].name;
        let warned = warned.entry(name).or_default();
        if !warned.iter().any(|&w| same_function_type(objects, w, r).unwrap_or(false)) {
            warned.push(r);
            let message = signature_mismatch(objects, name, r, definition)?;
            diagnostics.warn(format_args!("{message}"));
        }
        objects[r.0].import_constraints.retain(|&si| si != r.1);
        make_signature_stub(objects, r, storage)?;
        definition_stubs.insert(r);
    }
    Ok(())
}
/// The function symbols of each of `names`, in object and symbol order. Every
/// symbol in the link is looked at once, and none when there are no names.
pub fn symbols_named<'a, 'n>(
    objects: &[Object<'a>],
    names: impl ExactSizeIterator<Item = &'n str>,
) -> HashMap<&'a str, Vec<Ref>> {
    let mut found = HashMap::<_, Vec<_>>::new();
    if names.len() == 0 {
        return found;
    }
    let names: Vec<_> = names.collect();
    // Comparing with a few names is faster than hashing every symbol's.
    let set = (names.len() > 8).then(|| names.iter().copied().collect::<HashSet<_>>());
    for (oi, object) in objects.iter().enumerate() {
        for (si, symbol) in object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.kind == 0) {
            if set.as_ref().map_or_else(|| names.contains(&symbol.name), |set| set.contains(symbol.name)) {
                found.entry(symbol.name).or_default().push((oi, si));
            }
        }
    }
    found
}
/// Drop the exports of those of `refs`, one name's symbols, that `lose` it.
pub fn unexport(objects: &mut [Object<'_>], refs: &[Ref], lose: impl Fn(&Ref) -> bool) {
    for refs in refs.chunk_by(|a, b| a.0 == b.0) {
        let object = &mut objects[refs[0].0];
        let losing = refs.iter().filter(|r| lose(r)).map(|&(_, si)| {
            object.symbols[si].flags &= !0x20;
            object.symbols[si].index
        });
        let indices: Vec<_> = losing.collect();
        if !indices.is_empty() {
            object.exports.retain(|(_, index)| !indices.contains(index));
        }
    }
}
pub fn make_signature_stub<'a>(
    objects: &mut [Object<'a>],
    (oi, si): Ref,
    storage: &'a bald_input_storage::LinkStorage,
) -> Result<()> {
    let object = &mut objects[oi];
    let old_index = object.symbols[si].index;
    let initializer = object.global_refs.iter().flatten().any(|reference| {
        reference.kind == 0 && reference.index == old_index && object.initializer_symbol(reference).ok() == Some(si)
    });
    object.initializer_symbols.take();
    let symbol = &mut object.symbols[si];
    let ty = if (symbol.index as usize) < object.imports.len() {
        object.imports[symbol.index as usize].ty
    } else {
        object.functions[symbol.index as usize - object.imports.len()]
    };
    symbol.index = (object.imports.len() + object.code.len()).try_into()?;
    if initializer {
        for reference in object.global_refs.iter_mut().flatten() {
            if reference.kind == 0 && reference.index == old_index {
                reference.index = symbol.index;
            }
        }
    }
    symbol.flags = (symbol.flags & !(0x10 | 0x20 | 3)) | 2 | 4;
    symbol.name = storage.retain(format!("signature_mismatch:{}", symbol.name));
    object.functions.push(ty);
    object.code.push(Chunk::new(TRAP_BODY, 0));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_wasm_object::object::Import;

    /// Short name lists are compared and long ones hashed: both find what a
    /// scan for each name finds.
    #[test]
    fn symbols_are_found_as_by_a_scan_for_each_name() {
        let names: Vec<_> = (0..20).map(|i| format!("f{}", i % 13)).collect();
        let objects: Vec<_> = (0..3)
            .map(|oi| Object {
                symbols: (names.iter().enumerate())
                    .map(|(i, name)| {
                        let kind = u8::from((i + oi) % 4 == 0);
                        Symbol { name, flags: 0, kind, index: 0, size: 0, offset: 0, alignment: 0 }
                    })
                    .collect(),
                ..Object::default()
            })
            .collect();
        for count in 0..=13 {
            let found = symbols_named(&objects, names[..count].iter().map(String::as_str));
            for name in &names[..count] {
                let expected: Vec<Ref> = (objects.iter().enumerate())
                    .flat_map(|(oi, o)| (0..o.symbols.len()).map(move |si| (oi, si)))
                    .filter(|&(oi, si)| objects[oi].symbols[si].kind == 0 && objects[oi].symbols[si].name == name)
                    .collect();
                assert_eq!(found[name.as_str()], expected);
            }
            assert_eq!(found.len(), count);
        }
    }

    /// Two objects' types: plain ones, some repeated, a recursive one, one
    /// that names another, and a group of two.
    #[test]
    fn a_retyped_import_takes_the_first_equal_type() {
        let sections: [&[&[u8]]; 2] = [
            &[
                &[0x60, 0, 0],
                &[0x60, 1, 0x7f, 0],
                &[0x60, 0, 0],
                &[0x60, 1, 0x64, 0, 0],
                &[0x4e, 2, 0x60, 0, 0, 0x60, 1, 0x7e, 0],
                &[0x60, 1, 0x7e, 0],
            ],
            &[
                &[0x60, 1, 0x7e, 0],
                &[0x60, 0, 0],
                &[0x60, 1, 0x64, 1, 0],
                &[0x4e, 2, 0x60, 0, 0, 0x60, 1, 0x7e, 0],
                &[0x4e, 1, 0x60, 1, 0x64, 5, 0],
                &[0x60, 1, 0x7c, 0],
                &[0x60, 1, 0x7f, 0],
                &[0x60, 1, 0x7c, 0],
            ],
        ];
        let [target, source] = sections.map(|groups| {
            let mut types = InputTypes::default();
            types.read(&[&[groups.len() as u8], groups.concat().as_slice()].concat()).unwrap();
            types
        });
        let len = source.len() as u32;
        for order in [(0..len).collect::<Vec<_>>(), (0..len).rev().collect(), vec![5, 0, 7, 4, 3, 5, 2, 6, 1]] {
            let symbol = Symbol { name: "f", flags: 0x10, kind: 0, index: 0, size: 0, offset: 0, alignment: 0 };
            let mut object = Object {
                type_info: target.clone(),
                imports: vec![Import { module: "env", name: "f", ty: 0 }],
                symbols: vec![symbol],
                ..Object::default()
            };
            let mut retyped = Retyped::default();
            for ty in order {
                let base = object.type_info.len() as u32;
                let first = (0..base).find(|&i| object.type_info.equivalent(i, &source, ty)).unwrap_or(base + ty);
                retyped.retype(7, &mut object, 0, &source, ty).unwrap();
                assert_eq!(object.imports[0].ty, first);
                assert!(object.type_info.equivalent(first, &source, ty));
            }
        }
    }
}
