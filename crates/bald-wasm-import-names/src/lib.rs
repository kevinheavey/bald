#![forbid(unsafe_code)]
//! Check the kind and import spelling of unresolved symbols, and function ABIs.
pub mod function_order;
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
pub type ImportNames<'a> = HashMap<&'a str, (u8, bool, &'a str, Option<&'a str>, usize)>;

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

/// wasm-ld checks import spellings before a definition of another type
/// turns the references it met into trapping stubs: check them while they
/// are still references, when a name `applies`. Names that LTO objects
/// define are left to [`import_names`]: wasm-ld forgets their spelling at
/// the IR definition.
pub fn check_before_stubs(
    objects: &[Object<'_>],
    active: &[bool],
    defs: &Definitions<'_>,
    applies: impl Fn(&str) -> bool,
) -> Result<()> {
    let ir: HashSet<&str> = (objects.iter().zip(active))
        .filter(|(o, a)| **a && o.name.starts_with(LTO_OBJECT))
        .flat_map(|(o, _)| o.symbols.iter().filter(|s| !s.local() && !s.undefined()).map(|s| s.name))
        .collect();
    if (objects.iter().zip(active)).any(|(o, &a)| {
        a && o.import_constraints.iter().any(|&si| applies(o.symbols[si].name) && !ir.contains(o.symbols[si].name))
    }) {
        names_except(objects, active, defs, &ir)?;
    }
    Ok(())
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
    if constrained.is_empty() {
        collect_names::<false>(objects, active, defs, &constrained, skip)
    } else {
        collect_names::<true>(objects, active, defs, &constrained, skip)
    }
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
    for (oi, o) in objects.iter().enumerate().filter(|&(oi, _)| ORDERED && active[oi]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if !s.undefined() && !s.local() && constrained.contains(s.name) {
                let key = encounter(objects, (oi, si));
                defined.entry(s.name).and_modify(|first| *first = key.min(*first)).or_insert(key);
            }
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
    for (oi, o) in objects.iter().enumerate().filter(|&(oi, _)| active[oi]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if !s.undefined()
                || s.local()
                || (!skip.is_empty() && skip.contains(s.name))
                || (ORDERED && o.redirected_imports.contains(&si))
                || if ORDERED {
                    defined.get(s.name).is_some_and(|&first| encounter(objects, (oi, si)) > first)
                        || (defs.contains_key(s.name) && !constrained.contains(s.name))
                } else {
                    defs.contains_key(s.name)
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
            let (kind, first_tls, module, first_name, first) =
                names.entry(s.name).or_insert((s.kind, tls, import_module, name, oi));
            ensure!(*kind == s.kind, "symbol kind mismatch for {}", s.name);
            ensure!(*first_tls == tls, "TLS attribute mismatch for {}", s.name);
            if let Some(name) = name {
                let existing = *first_name.get_or_insert(name);
                ensure!(
                    existing == name,
                    "import name mismatch for symbol: {}\n>>> defined as {existing} in {}\n\
                     >>> defined as {name} in {}",
                    s.name,
                    member(&objects[*first].name),
                    member(&o.name)
                );
            }
            ensure!(
                *module == import_module,
                "import module mismatch for symbol: {}\n>>> defined as {module} in {}\n\
                 >>> defined as {} in {}",
                s.name,
                member(&objects[*first].name),
                import_module,
                member(&o.name)
            );
        }
    }
    if ORDERED {
        names.retain(|name, _| !defs.contains_key(name));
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
/// IR refers to it, wherever LTO's code then takes only its address.
/// wasm-ld meets IR's references where their bitcode is (`ir_references`:
/// how many objects precede it), not where LTO's objects are.
pub fn undefined_function_traits<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    ir_references: &HashMap<String, usize>,
) -> [HashSet<&'a str>; 2] {
    let (mut first, mut ir) = (HashMap::new(), HashSet::new());
    for (oi, o) in objects.iter().enumerate().filter(|&(oi, _)| active[oi]) {
        let lto = o.name.starts_with(LTO_OBJECT);
        for (si, s) in o.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0 && s.undefined() && !s.local()) {
            let bitcode = ir_references.get(s.name).filter(|_| lto);
            let at = bitcode.map_or_else(|| encounter(objects, (oi, si)), |&p| (p, std::cmp::Reverse(usize::MAX), si));
            let met = (at, s.flags & 4 != 0);
            let entry = first.entry(s.name).or_insert(met);
            *entry = met.min(*entry);
            if lto {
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
        for rel in objects[oi].relocs(chunk).iter().filter(|rel| rel.kind != 23) {
            if let Some(index) = rel.symbol_index() {
                reached.insert(resolve(bald_wasm_resolution::link::symbol_ref(oi, index)));
            }
        }
    }
    reached
}
