#![forbid(unsafe_code)]
//! Check the kind and import spelling of unresolved symbols, and function ABIs.
pub mod function_order;
pub mod got_order;
pub mod numbers;
pub mod synthetic;
pub mod type_import_order;
use anyhow::{Result, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::{Import, Object};
use bald_wasm_resolution::link::{encounter, same_function_type, signature_mismatch};
use hashbrown::{HashMap, HashSet};

/// How bald-wasm-archive-lto names the objects LTO compiles.
pub const LTO_OBJECT: &str = "<LTO object ";

/// Kind, TLS attribute, import module, explicit name and first referring input.
pub type ImportNames<'a> = HashMap<&'a str, (u8, bool, &'a str, Option<&'a str>, (usize, usize))>;

/// An explicit import spelling applies to every declaration of its symbol.
pub fn spelling<'a>(names: &ImportNames<'a>, symbol: &str, import: &Import<'a>) -> Import<'a> {
    let Some(&(_, _, module, name, _)) = names.get(symbol) else {
        return import.clone();
    };
    Import { module, name: name.unwrap_or(import.name), ..import.clone() }
}

/// Whether any merged declaration supplies an explicit import name.
pub fn explicit_name(names: &ImportNames<'_>, symbol: &bald_wasm_object::object::Symbol<'_>) -> bool {
    symbol.flags & 0x40 != 0 || (symbol.kind == 0 && names.get(symbol.name).is_some_and(|entry| entry.3.is_some()))
}

/// Like wasm-ld, every reference to a symbol shares its one import: an
/// explicit import name or module must agree with the references before it,
/// and a reference without an explicit name takes the one given elsewhere.
pub fn import_names<'a>(objects: &[Object<'a>], active: &[bool], defs: &Definitions<'a>) -> Result<ImportNames<'a>> {
    names_except(objects, active, defs, &HashSet::new())
}

/// [`import_names`], where a name that a shared library defines is imported
/// from it, as `env` and the name itself: as in wasm-ld, that definition
/// replaces the import attributes of the references.
pub fn import_names_from_libraries<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    defs: &Definitions<'a>,
    shared: impl Fn(&str) -> bool,
) -> Result<ImportNames<'a>> {
    let found: HashMap<&str, _> = (objects.iter().enumerate())
        .filter(|&(oi, _)| active[oi])
        .flat_map(|(oi, o)| o.import_constraints.iter().map(move |&si| ((oi, si), &o.symbols[si])))
        .filter(|(_, s)| !defs.contains_key(s.name) && shared(s.name))
        .map(|(r, s)| (s.name, (s.kind, false, "env", Some(s.name), r)))
        .collect();
    let mut names = names_except(objects, active, defs, &found.keys().copied().collect())?;
    names.extend(found);
    Ok(names)
}

/// wasm-ld checks import spellings before a definition of another type
/// turns the references it met into trapping stubs: check them while they
/// are still references, when a name `applies`. Names that LTO objects
/// define are left to [`import_names`]: wasm-ld forgets their spelling at
/// the IR definition, and checks LTO's references to them again. Returns
/// those names.
pub fn check_before_stubs<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    defs: &Definitions<'a>,
    applies: impl Fn(&str) -> bool,
) -> Result<HashSet<&'a str>> {
    let ir: HashSet<&str> = (objects.iter().zip(active))
        .filter(|(o, a)| **a && o.name.starts_with(LTO_OBJECT))
        .flat_map(|(o, _)| o.symbols.iter().filter(|s| !s.local() && !s.undefined()).map(|s| s.name))
        .collect();
    if (objects.iter().zip(active)).any(|(o, &a)| {
        a && o.import_constraints.iter().any(|&si| applies(o.symbols[si].name) && !ir.contains(o.symbols[si].name))
    }) {
        names_except(objects, active, defs, &ir)?;
    }
    Ok(ir)
}

fn names_except<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    defs: &Definitions<'a>,
    skip: &HashSet<&str>,
) -> Result<ImportNames<'a>> {
    // Unresolved imports already share their spelling check. Only a constrained
    // declaration resolved by a later definition needs additional history.
    let constrained: HashSet<_> = objects
        .iter()
        .enumerate()
        .filter(|(oi, _)| active[*oi])
        .flat_map(|(_, object)| object.import_constraints.iter().map(|&si| object.symbols[si].name))
        .filter(|name| defs.contains_key(name))
        .collect();
    // A reference wasm-ld meets while an archive member only offers the name
    // (a LazySymbol) records no import attributes either.
    let lazy = (objects.iter().zip(active)).any(|(o, &a)| a && !o.lazy_offers.is_empty());
    if constrained.is_empty() && !lazy {
        collect_names::<false>(objects, active, defs, &constrained, skip)
    } else {
        collect_names::<true>(objects, active, defs, &constrained, skip)
    }
}

/// [`import_names`] as wasm-ld checks them before `--wrap` renames: a direct
/// call of another type resets the attributes of the address-only
/// declarations met before it (`addUndefinedFunction`'s `replaceSym`),
/// which `normalize_import_signatures` only applies later.
pub fn check_retyped<'a>(objects: &[Object<'a>], active: &[bool], defs: &Definitions<'a>) -> Result<()> {
    collect_names::<true>(objects, active, defs, &HashSet::new(), &HashSet::new()).map(drop)
}

fn collect_names<'a, const ORDERED: bool>(
    objects: &[Object<'a>],
    active: &[bool],
    defs: &Definitions<'a>,
    constrained: &HashSet<&str>,
    skip: &HashSet<&str>,
) -> Result<ImportNames<'a>> {
    let mut names = ImportNames::new();
    // Where wasm-ld first meets a definition of each constrained name: a
    // reference it meets later binds to that definition, unchecked.
    let mut defined = HashMap::new();
    // A prevailing IR definition holds the name from its bitcode file until
    // LTO undefines it, attributes and all (LTO.cpp `undefine`): LTO
    // objects' references are checked again among themselves, up to the
    // compiled definition, apart from the native references met before.
    let lto_won = |name: &str| defs.get(name).is_some_and(|&(d, _)| objects[d].name.starts_with(LTO_OBJECT));
    let lto_epoch = |o: &Object<'_>, name: &str| ORDERED && o.name.starts_with(LTO_OBJECT) && lto_won(name);
    let (mut lto_defined, mut lto_names) = (HashMap::new(), ImportNames::new());
    for (oi, o) in objects.iter().enumerate().filter(|&(oi, _)| ORDERED && active[oi]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if !s.undefined() && !s.local() && constrained.contains(s.name) {
                let key = encounter(objects, (oi, si));
                let first = |map: &mut HashMap<_, _>| {
                    map.entry(s.name).and_modify(|first| *first = key.min(*first)).or_insert(key);
                };
                first(&mut defined);
                if lto_epoch(o, s.name) {
                    first(&mut lto_defined);
                }
            }
        }
    }
    // From the first lazy offer of a name on, wasm-ld's references meet a
    // LazySymbol, or the definition its extraction adds, and record no
    // import name or module (SymbolTable::addUndefinedFunction, addLazy),
    // until LTO undefines a prevailing IR definition for LTO's objects.
    let mut offered = HashMap::new();
    for (o, _) in objects.iter().zip(active).filter(|(_, a)| ORDERED && **a) {
        for &(si, listed) in &o.lazy_offers {
            let key = (listed, std::cmp::Reverse(usize::MAX), 0);
            offered.entry(o.symbols[si].name).and_modify(|first| *first = key.min(*first)).or_insert(key);
        }
    }
    // Each name's declaration type and whether a direct call has fixed it:
    // a call of another type replaces an address-only declaration, import
    // spelling and all, before its spelling is respelled to match.
    let mut typed: HashMap<&str, ((usize, usize), bool)> = HashMap::new();
    // wasm-ld meets IR references as direct calls where their bitcode is,
    // which LTO objects do not record: their names keep their first spelling.
    let ir_referenced: HashSet<&str> = (objects.iter().zip(active))
        .filter(|(o, a)| ORDERED && **a && o.name.starts_with(LTO_OBJECT))
        .flat_map(|(o, _)| o.symbols.iter().filter(|s| s.kind == 0 && s.undefined()).map(|s| s.name))
        .collect();
    // The retyping reset and the first spelling follow wasm-ld's encounter
    // order, which lists an extracted member before the file that extracted
    // it although its symbols are met later.
    let references = || {
        (objects.iter().enumerate())
            .filter(|&(oi, _)| active[oi])
            .flat_map(|(oi, o)| (0..o.symbols.len()).map(move |si| (oi, si)))
            .filter(|&(oi, si)| {
                let s = &objects[oi].symbols[si];
                // Most references are to definitions, and stop here.
                s.undefined() && !s.local() && (!defs.contains_key(s.name) || constrained.contains(s.name))
            })
    };
    let mut sorted: Vec<(usize, usize)> = if ORDERED { references().collect() } else { Vec::new() };
    sorted.sort_by_cached_key(|&r| encounter(objects, r));
    for (oi, si) in sorted.into_iter().chain((!ORDERED).then(references).into_iter().flatten()) {
        let (o, s) = (&objects[oi], &objects[oi].symbols[si]);
        if (!skip.is_empty() && skip.contains(s.name))
            || (ORDERED && o.redirected_imports.contains(&si))
            || if ORDERED {
                let at = || encounter(objects, (oi, si));
                let defined = if lto_epoch(o, s.name) { &lto_defined } else { &defined };
                defined.get(s.name).is_some_and(|&first| at() > first)
                    || (offered.get(s.name))
                        .is_some_and(|&first| at() > first && !(o.name.starts_with(LTO_OBJECT) && lto_won(s.name)))
            } else {
                false
            }
        {
            continue;
        }
        let imports: &[_] = match s.kind {
            0 => &o.imports,
            2 => &o.globals,
            4 => &o.tag_imports,
            5 => &o.tables,
            _ => &[],
        };
        let import = imports.get(s.index as usize);
        let import_module = import.map_or("", |i| i.module);
        let name = import.filter(|_| s.flags & 0x40 != 0).map(|i| i.name);
        let tls = s.kind == 1 && s.flags & 0x100 != 0;
        if ORDERED && s.kind == 0 {
            let called = o.is_called_directly(si);
            match typed.get_mut(s.name) {
                Some((ty, was_called)) => {
                    if called
                        && !*was_called
                        && !ir_referenced.contains(s.name)
                        && !same_function_type(objects, *ty, (oi, si))?
                    {
                        names.remove(s.name);
                        *ty = (oi, si);
                    }
                    *was_called |= called;
                }
                None => drop(typed.insert(s.name, ((oi, si), called))),
            }
        }
        let names = if lto_epoch(o, s.name) { &mut lto_names } else { &mut names };
        let (kind, first_tls, module, first_name, first) =
            names.entry(s.name).or_insert((s.kind, tls, import_module, name, (oi, si)));
        ensure!(
            *kind == s.kind,
            "symbol kind mismatch for {} in {} and {}",
            s.name,
            member(&objects[first.0].name),
            member(&o.name)
        );
        if *first_tls != tls {
            let ordinary = if tls { *first } else { (oi, si) };
            ensure!(bald_wasm_resolution::link::may_be_tls(objects, ordinary), "TLS attribute mismatch for {}", s.name);
            *first_tls = true;
        }
        if let Some(name) = name {
            let existing = *first_name.get_or_insert(name);
            ensure!(
                existing == name,
                "import name mismatch for symbol: {}\n>>> defined as {existing} in {}\n\
                 >>> defined as {name} in {}",
                s.name,
                member(&objects[first.0].name),
                member(&o.name)
            );
        }
        ensure!(
            *module == import_module,
            "import module mismatch for symbol: {}\n>>> defined as {module} in {}\n\
             >>> defined as {} in {}",
            s.name,
            member(&objects[first.0].name),
            import_module,
            member(&o.name)
        );
    }
    if ORDERED {
        // A name still lazy when wasm-ld demotes it keeps no attributes.
        names.retain(|name, _| !defs.contains_key(name) && !offered.contains_key(name));
    }
    Ok(names)
}

/// Cooperative TLS entry points have an ABI even when an input defines them.
pub fn check_tls_signature(objects: &[Object<'_>], r: (usize, usize), memory64: bool, name: &str) -> Result<()> {
    let pointer = if memory64 { 0x7e } else { 0x7f };
    let ty = objects[r.0].type_info.function(bald_wasm_resolution::link::function_type_index(objects, r)?)?;
    let set = name == "__wasm_set_tls_base";
    let pointers = [pointer];
    let params = if set { &pointers[..] } else { &[][..] };
    let results = if set { &[][..] } else { &pointers[..] };
    ensure!(
        ty.params() == params && ty.results() == results,
        "function signature mismatch: {name}\n>>> defined as {} in <internal>\n>>> defined as {} in {}",
        if set {
            format!("({}) -> void", if memory64 { "i64" } else { "i32" })
        } else {
            format!("() -> {}", if memory64 { "i64" } else { "i32" })
        },
        bald_wasm_resolution::link::signature_text(objects, r)?,
        member(&objects[r.0].name)
    );
    Ok(())
}

/// Function-index uses in live initializers cannot be served by GOT.func alone.
fn initializer_functions(
    objects: &[Object<'_>],
    active: &[bool],
    globals: &std::collections::BTreeSet<(usize, usize)>,
    resolve: impl Fn((usize, usize)) -> (usize, usize),
    functions: &mut HashSet<(usize, usize)>,
) {
    for &(oi, gi) in globals {
        for reference in objects[oi].global_refs[gi].iter().filter(|r| r.kind == 0) {
            if let Ok(si) = objects[oi].global_symbol(gi, reference) {
                functions.insert(resolve((oi, si)));
            }
        }
    }
    for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        // `__wasm_call_ctors` calls each constructor, an undefined one too.
        functions.extend(object.constructors.iter().map(|&(_, si)| resolve((oi, si))));
        for (_, element) in object.runtime_elements() {
            for value in &element.values {
                functions.extend(
                    value.symbols.iter().filter(|&&(kind, _)| kind == 0).map(|&(_, si)| resolve((oi, si as usize))),
                );
            }
        }
    }
}

/// As in current wasm-ld, nothing can stand in for a function that code
/// calls with two signatures and nothing defines, weak or not. wasm-ld
/// keeps a variant per signature an object calls it with, live or not, and
/// names the first two.
pub fn signature_conflicts(
    objects: &[Object<'_>],
    active: &[bool],
    resolve: impl Fn((usize, usize)) -> (usize, usize),
) -> Result<()> {
    let unresolved = || {
        (objects.iter().enumerate())
            .filter(|&(oi, _)| active[oi])
            .flat_map(|(oi, o)| {
                (o.symbols.iter().enumerate())
                    .filter(|(_, s)| s.kind == 0 && s.undefined() && !s.local())
                    .map(move |(si, s)| (s.name, (oi, si)))
            })
            .filter(|&(_, r)| resolve(r) == r)
    };
    // Signatures rarely disagree, so look for direct calls only then.
    let mut first = HashMap::new();
    let mut mixed = HashSet::new();
    for (name, r) in unresolved() {
        let &mut other = first.entry(name).or_insert(r);
        if !same_function_type(objects, other, r)? {
            mixed.insert(name);
        }
    }
    if mixed.is_empty() {
        return Ok(());
    }
    // wasm-ld meets an IR reference as a call, so by the time LTO's calls
    // come, the declaration that typed the symbol can no longer give way:
    // the first native call, else the first native declaration, else LTO's.
    let mut typed = HashMap::<&str, [Option<(usize, usize)>; 3]>::new();
    for (name, r) in unresolved().filter(|(name, _)| mixed.contains(name)) {
        let slot = if objects[r.0].name.starts_with(LTO_OBJECT) {
            2
        } else {
            usize::from(!objects[r.0].is_called_directly(r.1))
        };
        typed.entry(name).or_default()[slot].get_or_insert(r);
    }
    let mut called = HashMap::new();
    let mut reported = HashSet::new();
    let mut errors = Vec::new();
    for (name, r) in unresolved().filter(|(name, _)| mixed.contains(name)) {
        if !objects[r.0].is_called_directly(r.1) {
            continue;
        }
        let &mut mut other = called.entry(name).or_insert(r);
        if objects[r.0].name.starts_with(LTO_OBJECT) {
            other = typed[name].into_iter().flatten().next().unwrap_or(other);
        }
        if !same_function_type(objects, other, r)? && reported.insert(name) {
            errors.push(signature_mismatch(objects, name, other, r)?);
        }
    }
    ensure!(errors.is_empty(), "{}", errors.join("\n"));
    Ok(())
}

/// A side module exports its weak body, while calls use the loader's winner.
/// wasm-ld applies this even under -Bsymbolic.
pub fn weak_calls<'a>(
    opts: &bald_wasm_options::Options,
    objects: &[Object<'a>],
    symbols: &[(usize, usize)],
    _called: &HashSet<(usize, usize)>,
    type_maps: &[Vec<u32>],
    suppressed: &HashSet<String>,
    imports: &mut Vec<(Import<'a>, u32)>,
) -> Result<()> {
    for &r in symbols {
        let s = &objects[r.0].symbols[r.1];
        // A name whose first-seen signature variant lost is wasm-ld's stub,
        // which the loader never binds.
        if preemptible(s) && (suppressed.is_empty() || !suppressed.contains(s.name)) {
            let ty = type_maps[r.0][bald_wasm_resolution::link::function_type_index(objects, r)? as usize];
            imports.push((Import { module: "env", name: bald_wasm_wrap::wrap::output_name(opts, s.name), ty: 0 }, ty));
        }
    }
    Ok(())
}

/// wasm-ld also imports a shared library's live public weak globals and
/// tags, for the loader to override, while code keeps using their
/// definitions. Returns whether it added a global.
pub fn weak_definitions<'a>(
    opts: &bald_wasm_options::Options,
    objects: &[Object<'a>],
    symbols: &[(usize, usize)],
    type_maps: &[Vec<u32>],
    globals: &mut Vec<Import<'a>>,
    tags: &mut Vec<(Import<'a>, u32)>,
) -> Result<bool> {
    let before = globals.len();
    for &(oi, si) in symbols {
        let (o, s) = (&objects[oi], &objects[oi].symbols[si]);
        if !matches!(s.kind, 2 | 4) || !s.weak() || s.undefined() || s.local() || s.flags & 4 != 0 {
            continue;
        }
        let (name, index) = (bald_wasm_wrap::wrap::output_name(opts, s.name), s.index as usize);
        if s.kind == 2 {
            let ty = bald_wasm_value_types::remap_value(o.global_types[index - o.globals.len()], &type_maps[oi])?;
            globals.push(Import { module: "env", name, ty });
        } else {
            let ty = type_maps[oi][o.tags[index - o.tag_imports.len()] as usize];
            tags.push((Import { module: "env", name, ty: 0 }, ty));
        }
    }
    Ok(globals.len() != before)
}

fn preemptible(s: &bald_wasm_object::object::Symbol<'_>) -> bool {
    s.kind == 0 && s.weak() && !s.undefined() && !s.local() && s.flags & 4 == 0
}

pub fn weak_call_indices(
    opts: &bald_wasm_options::Options,
    objects: &[Object<'_>],
    symbols: &[(usize, usize)],
    imports: &[(Import<'_>, u32)],
) -> HashMap<(usize, usize), u32> {
    let names: HashMap<_, _> = imports
        .iter()
        .enumerate()
        .filter(|(_, (i, _))| i.module == "env")
        .map(|(index, (i, _))| (i.name, index as u32))
        .collect();
    symbols
        .iter()
        .filter_map(|&r| {
            let s = &objects[r.0].symbols[r.1];
            preemptible(s)
                .then(|| names.get(bald_wasm_wrap::wrap::output_name(opts, s.name)).map(|&index| (r, index)))
                .flatten()
        })
        .collect()
}

/// Functions referenced by direct calls, constant-expression initializers
/// and other function-index relocations (`R_WASM_FUNCTION_INDEX_I32`, even
/// in data): each needs a function index, not just a table slot.
pub fn direct_calls(
    objects: &[Object<'_>],
    active: &[bool],
    code: impl Iterator<Item = (usize, usize)>,
    data: impl Iterator<Item = (usize, usize)>,
    globals: &std::collections::BTreeSet<(usize, usize)>,
    resolve: impl Fn((usize, usize)) -> (usize, usize),
) -> HashSet<(usize, usize)> {
    let code = code.map(|(oi, ci)| (oi, &objects[oi].code[ci]));
    let data = data.map(|(oi, di)| (oi, &objects[oi].data[di]));
    let mut functions = code
        .chain(data)
        .flat_map(|(oi, chunk)| {
            objects[oi]
                .relocs(chunk)
                .iter()
                .filter(|rel| matches!(rel.kind, 0 | 26))
                .map(|rel| resolve((oi, rel.index())))
                .collect::<Vec<_>>()
        })
        .collect();
    initializer_functions(objects, active, globals, resolve, &mut functions);
    functions
}

/// What wasm-ld's one symbol for each unresolved function says that its
/// references do not: hidden, if the reference it met first is; called, if
/// IR refers to it (even where LTO's code then takes only its address or
/// drops it), or any object calls it, in dead code too: wasm-ld marks a
/// symbol called from every R_WASM_FUNCTION_INDEX_LEB relocation it parses
/// (InputFiles.cpp `isCalledDirectly`). wasm-ld meets IR's references where
/// their bitcode is (`ir_references`: how many objects precede it), not
/// where LTO's objects are.
pub fn undefined_function_traits<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    ir_references: &HashMap<String, usize>,
) -> [HashSet<&'a str>; 2] {
    let (mut first, mut ir) = (HashMap::new(), HashSet::new());
    for (oi, o) in objects.iter().enumerate().filter(|&(oi, _)| active[oi]) {
        let lto = o.name.starts_with(LTO_OBJECT);
        for rel in o.code.iter().flat_map(|chunk| o.relocs(chunk).iter()).filter(|rel| rel.kind == 0) {
            if let Some(s) = o.symbols.get(rel.index()).filter(|s| s.undefined() && !s.local()) {
                ir.insert(s.name);
            }
        }
        for (si, s) in o.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0 && s.undefined() && !s.local()) {
            let bitcode = ir_references.get(s.name).filter(|_| lto);
            let at = bitcode.map_or_else(|| encounter(objects, (oi, si)), |&p| (p, std::cmp::Reverse(usize::MAX), si));
            let met = (at, s.flags & 4 != 0);
            let entry = first.entry(s.name).or_insert(met);
            *entry = met.min(*entry);
            if lto || ir_references.contains_key(s.name) {
                ir.insert(s.name);
            }
        }
    }
    [first.into_iter().filter(|(_, (_, hidden))| *hidden).map(|(name, _)| name).collect(), ir]
}

/// What relocations in live `code` and `data` reach, but for self-relative
/// pointers, as `resolve` gives it.
pub fn reached_absolutely(
    objects: &[Object<'_>],
    code: impl Iterator<Item = (usize, usize)>,
    data: impl Iterator<Item = (usize, usize)>,
    resolve: impl Fn((usize, usize)) -> (usize, usize),
) -> HashSet<(usize, usize)> {
    let chunks =
        code.map(|(oi, ci)| (oi, &objects[oi].code[ci])).chain(data.map(|(oi, di)| (oi, &objects[oi].data[di])));
    let mut reached = HashSet::new();
    for (oi, chunk) in chunks {
        for rel in objects[oi].relocs(chunk).iter().filter(|rel| !matches!(rel.kind, 23 | 27)) {
            if let Some(index) = rel.symbol_index() {
                reached.insert(resolve(bald_wasm_resolution::link::symbol_ref(oi, index)));
            }
        }
    }
    reached
}

/// As in wasm-ld, a function or tag of a shared library cannot share its name
/// with an object's definition of another kind: the library would call it.
pub fn check_library_kinds(
    libraries: &[bald_wasm_dso::dso::Library],
    objects: &[Object<'_>],
    defs: &Definitions<'_>,
) -> Result<()> {
    for library in libraries {
        for (name, export) in &library.exports {
            let kind = match export.kind {
                bald_wasm_dso::dso::ExportType::Function(_) => 0,
                bald_wasm_dso::dso::ExportType::Tag(_) => 4,
                bald_wasm_dso::dso::ExportType::Global(_) => continue,
            };
            let Some(&(o, s)) = defs.get(name.as_str()) else { continue };
            let symbol = &objects[o].symbols[s];
            ensure!(
                symbol.undefined() || symbol.kind == kind,
                "symbol type mismatch for {name} in {} and {}",
                member(&objects[o].name),
                library.name
            );
        }
    }
    Ok(())
}

/// What to add to an error about an undefined symbol that `file` references.
/// A name that no bitcode has comes from code generation: a libcall, or a
/// runtime function that another LLVM calls by another name than the one the
/// bitcode's libraries define.
pub fn lto_note(file: &str) -> &'static str {
    if file.starts_with(LTO_OBJECT) {
        "\n>>> referenced only by code that LTO generated; if the runtime libraries \
         come from another LLVM, name that LLVM's libLTO with --lto-library"
    } else {
        ""
    }
}
