//! Redirect symbol references while retaining an independently resolvable alias
//! for the original body. Partial output writes that alias under its original
//! name, so later objects still see the unwrapped definition.
use crate::{Options, link::function_type_index, object::Object};
use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_binary::binary::{blob, name as name_write, section, uint};
use hashbrown::{HashMap, HashSet};

/// The names that the effective wraps reference, as wasm-ld adds them. A
/// reference to `__real_` extracts nothing: wasm-ld resolves it to the
/// wrapped symbol only as the inputs already have it (see [`apply`]).
pub fn needed(wrapped: &[String], names: &mut crate::names::Names<'_>, needed: &mut HashSet<usize>) {
    for name in wrapped {
        needed.insert(names.intern(&format!("__wrap_{name}")));
    }
}

/// What [`needed`] does for a frontier kept incrementally: each decided
/// wrap's `__wrap_` name is needed from the decision on.
#[derive(Default)]
pub struct Wrappers(usize);

impl Wrappers {
    /// Record the wraps decided since the last call, adding their wrappers
    /// to `needed` where `unresolved`; returns the names added.
    pub fn decide(
        &mut self,
        wrapped: &[String],
        names: &mut crate::names::Names<'_>,
        needed: &mut HashSet<usize>,
        unresolved: impl Fn(usize, &crate::names::Names<'_>) -> bool,
    ) -> Vec<usize> {
        let mut added = Vec::new();
        for name in &wrapped[std::mem::replace(&mut self.0, wrapped.len())..] {
            let id = names.intern(&format!("__wrap_{name}"));
            if unresolved(id, names) && needed.insert(id) {
                added.push(id);
            }
        }
        added
    }
}

/// The names that active objects reference or define.
pub fn globals<'a>(objects: &[Object<'a>], active: &[bool]) -> HashSet<&'a str> {
    let active = objects.iter().zip(active).filter(|(_, active)| **active);
    active.flat_map(|(o, _)| &o.symbols).filter(|s| !s.local()).map(|s| s.name).collect()
}

/// [`globals`] of an archive link, whose objects join one by one.
pub struct Globals<'a> {
    /// None where there are only a few names to look for.
    names: Option<HashSet<&'a str>>,
    /// Which of the first objects were active.
    seen: Vec<bool>,
}

impl<'a> Globals<'a> {
    pub fn new(wraps: &bald_wasm_names::wrapping::WrapNames) -> Self {
        Self { names: (wraps.names().len() > 8).then(HashSet::new), seen: Vec::new() }
    }

    /// Whether an active object references or defines `name`.
    pub fn contains(&mut self, objects: &[Object<'a>], active: &[bool], name: &str) -> bool {
        let Some(names) = &mut self.names else {
            let mut active = objects.iter().zip(active).filter(|(_, active)| **active);
            return active.any(|(o, _)| o.symbols.iter().any(|s| !s.local() && s.name == name));
        };
        if !active.starts_with(&self.seen) {
            names.clear();
            self.seen.clear();
        }
        let new = self.seen.len();
        names.extend(globals(&objects[new..], &active[new..]));
        self.seen.extend_from_slice(&active[new..]);
        names.contains(name)
    }
}

/// The name of the object that stands in for a missing wrapper; nothing
/// in it comes from the inputs, so diagnostics name its referrers instead.
const MISSING_WRAPPER: &str = "<wrapper for ";
pub fn is_missing_wrapper(object: &Object) -> bool {
    object.name.starts_with(MISSING_WRAPPER)
}

/// Whether to keep the missing wrapper `name` of `object` without
/// `--gc-sections`. wasm-ld's `__wrap_` symbol is then live (Driver.cpp
/// addWrappedSymbols), so imported where undefined functions are; elsewhere
/// it is an error only for the code that refers to it.
pub fn keeps_missing(opts: &Options, object: &Object, name: &str) -> bool {
    let imported = || {
        !opts.pic()
            && (opts.unresolved.import_undefined
                || opts.import_dynamic()
                || opts.allowed_undefined.contains(output_name(opts, name)))
    };
    is_missing_wrapper(object) && (opts.relocatable() || imported())
}

pub fn output_name<'a>(opts: &Options, name: &'a str) -> &'a str {
    name.strip_prefix("__real_").filter(|n| opts.wrap.contains(n)).unwrap_or(name)
}
/// Preserve explicit import fields while undoing internal wrap aliases.
pub fn import_spelling<'a>(
    opts: &Options,
    mut import: bald_wasm_object::object::Import<'a>,
) -> bald_wasm_object::object::Import<'a> {
    import.name = output_name(opts, import.name);
    import
}

pub fn export_name(opts: &Options, name: &str) -> String {
    if opts.wrap.contains(name) { format!("__wrap_{name}") } else { output_name(opts, name).into() }
}

/// Where an export of `name` looks and what it is called. wasm-ld moves the
/// names' symbols one --wrap at a time, so where one wrap names another's
/// alias (--wrap=f --wrap=__wrap_f), the export follows the moves in order,
/// although references each move only once (see [`apply`]).
pub fn exported(opts: &Options, name: &str) -> (String, String) {
    let wraps = &opts.wrap;
    let chained = wraps.contains(name)
        && (wraps.contains(&format!("__wrap_{name}"))
            || (name.strip_prefix("__wrap_").or_else(|| name.strip_prefix("__real_")))
                .is_some_and(|inner| wraps.contains(inner)));
    if !chained {
        return (name.to_owned(), export_name(opts, name));
    }
    let mut found = name.to_owned();
    for wrapped in wraps.names().iter().rev() {
        if found == *wrapped {
            found = format!("__wrap_{wrapped}");
        } else if found.strip_prefix("__real_") == Some(wrapped) {
            found.clone_from(wrapped);
        }
    }
    // What a wrapped name defined itself is now under its __real_ name.
    (if wraps.contains(&found) { format!("__real_{found}") } else { found.clone() }, found)
}

/// The active objects' global symbols that have a wrapped name or one of its
/// aliases, in input order. Built when first asked for: where the inputs
/// define every such name, nothing does.
#[derive(Default)]
struct Named<'a>(Option<HashMap<&'a str, Vec<Ref>>>);

impl<'a> Named<'a> {
    fn of(&mut self, objects: &[Object<'a>], active: &[bool], wrapped: &HashSet<&str>, name: &str) -> &[Ref] {
        let named = self.0.get_or_insert_with(|| {
            // Most names have another length than any wrapped one.
            let lengths = wrapped.iter().fold(0_u64, |lengths, name| lengths | 1 << (name.len() % 64));
            let wrapped = |name: &str| lengths >> (name.len() % 64) & 1 != 0 && wrapped.contains(name);
            let mut named: HashMap<&str, Vec<Ref>> = HashMap::new();
            for (oi, object) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
                for (si, s) in object.symbols.iter().enumerate().filter(|(_, s)| !s.local()) {
                    let inner = s.name.strip_prefix("__wrap_").or_else(|| s.name.strip_prefix("__real_"));
                    if wrapped(s.name) || inner.is_some_and(wrapped) {
                        named.entry(s.name).or_default().push((oi, si));
                    }
                }
            }
            named
        });
        named.get(name).map_or(&[], Vec::as_slice)
    }
}

/// Whether a code, data or global relocation refers to the global symbol
/// `name`, or an input names its `__real_` or `__wrap_` symbol.
#[cold]
fn referenced(objects: &[Object<'_>], active: &[bool], name: &str) -> bool {
    let (real, wrapper) = (format!("__real_{name}"), format!("__wrap_{name}"));
    objects.iter().zip(active).filter(|(_, active)| **active).any(|(object, _)| {
        let mut named = Vec::new();
        for (si, s) in object.symbols.iter().enumerate().filter(|(_, s)| !s.local()) {
            if s.name == real || s.name == wrapper {
                return true;
            }
            if s.name == name {
                named.push(si);
            }
        }
        // Debug sections do not count: wasm-ld links them all the same.
        let chunks = object.code.iter().chain(&object.data).chain(&object.defined_globals);
        !named.is_empty()
            && chunks.into_iter().any(|chunk| {
                object.relocs(chunk).iter().any(|r| r.symbol_index().is_some_and(|i| named.contains(&(i.0 as usize))))
            })
    })
}

pub fn apply<'a>(
    wraps: &bald_wasm_names::wrapping::ResolvedWraps,
    relocatable: bool,
    objects: &mut Vec<Object<'a>>,
    active: &mut Vec<bool>,
    defs: &mut bald_wasm_definitions::definitions::Definitions<'a>,
    storage: &'a bald_input_storage::LinkStorage,
    kept: &HashSet<Ref>,
) -> Result<()> {
    if wraps.names().is_empty() {
        return Ok(());
    }
    // The original symbol keeps its insertion slot when --wrap redirects its
    // references. Partial links retain that original import through __real_.
    if objects.iter().all(|object| object.symbol_ranks.is_empty()) {
        let mut ranks = hashbrown::HashMap::new();
        for (object, &active) in objects.iter_mut().zip(active.iter()) {
            if !active {
                continue;
            }
            object.symbol_ranks = object
                .symbols
                .iter()
                .map(|symbol| {
                    if symbol.local() {
                        usize::MAX
                    } else {
                        let next = ranks.len();
                        *ranks.entry(symbol.name).or_insert(next)
                    }
                })
                .collect();
            object.symbol_end_rank = Some(ranks.len());
        }
    }
    // As in wasm-ld, every --wrap maps the symbols as they were before any
    // wrapping: with --wrap=foo --wrap=__wrap_foo, foo still reaches the
    // __wrap_foo definition, and only __wrap_foo's own references move on.
    let mut wrapped: Vec<(&String, Ref, String, _, _, _)> = Vec::new();
    let mut only_wrappers = Vec::new();
    let names: HashSet<&str> = wraps.names().iter().map(String::as_str).collect();
    let kept_names: HashSet<&str> = kept.iter().map(|&(o, s)| objects[o].symbols[s].name).collect();
    let mut done = HashSet::new();
    let mut named = Named::default();
    for name in wraps.names() {
        // When the variant holding the name loses to another signature, only
        // the references bound to that variant move; the `kept` ones stay.
        let split = kept_names.contains(name.as_str());
        let defined = if split { None } else { defs.get(name.as_str()).copied() };
        let primary: &[Ref] = if defined.is_some() { &[] } else { named.of(objects, active, &names, name) };
        let primary = primary.iter().copied().filter(|r| !kept.contains(r));
        let defined = defined
            .or_else(|| primary.clone().filter(|_| split).find(|&(oi, si)| !objects[oi].symbols[si].undefined()));
        // An undefined name takes the type of its first direct call, as an
        // import does (see `normalize_import_signatures`).
        let original = defined.or_else(|| {
            let mut references = primary.clone();
            let called = references.find(|&(oi, si)| objects[oi].is_called_directly(si));
            called.or_else(|| primary.clone().next())
        });
        // As in wasm-ld, __real_ of an undefined name is that symbol, bound
        // as every reference to it before wrapping merges: weak only if all
        // are. The __real_ references' own binding plays no part. A wrapper
        // that another --wrap adds is strong (see below).
        let weak = defined.is_none().then(|| {
            !name.strip_prefix("__wrap_").is_some_and(|inner| names.contains(inner))
                && primary.clone().map(|(oi, si)| &objects[oi].symbols[si]).all(|s| !s.undefined() || s.weak())
        });
        let Some(original) = original else {
            // An earlier --wrap alone names this missing wrapper: __real_ of
            // it is that wrapper.
            if let Some(inner) = name.strip_prefix("__wrap_")
                && done.contains(inner)
            {
                only_wrappers.push(name);
                continue;
            }
            // Only an archive member nothing extracted has the wrapped
            // symbol. wasm-ld then resolves __real_ to that lazy symbol and
            // calls an arbitrary function; a call to it traps here instead,
            // as to a missing weak function.
            if !relocatable {
                for &(oi, si) in named.of(objects, active, &names, &format!("__real_{name}")) {
                    let s = &mut objects[oi].symbols[si];
                    if s.kind == 0 && s.undefined() {
                        s.flags |= 1;
                    }
                }
            }
            continue;
        };
        if objects[original.0].symbols[original.1].kind != 0 {
            // wasm-ld moves the references to an undefined function wrapper,
            // which fails or crashes for any data reference. With none, the
            // wrap changes nothing and the link goes on, as in wasm-ld.
            ensure!(!referenced(objects, active, name), "--wrap requires a function symbol: {name}");
            continue;
        }
        let wrapper = format!("__wrap_{name}");
        let target = defs.get(wrapper.as_str()).copied();
        let target = target.or_else(|| named.of(objects, active, &names, &wrapper).first().copied());
        // wasm-ld adds the wrapper as a strong undefined symbol: a weak
        // declaration of a missing one no longer reads as null.
        if target.is_some_and(|(o, s)| objects[o].symbols[s].undefined()) {
            for &(oi, si) in named.of(objects, active, &names, &wrapper) {
                let s = &mut objects[oi].symbols[si];
                if s.undefined() {
                    s.flags &= !1;
                }
            }
        }
        done.insert(name.as_str());
        wrapped.push((name, original, wrapper, target, weak, split));
    }
    let mut renames = hashbrown::HashMap::new();
    let mut actions = hashbrown::HashMap::new();
    let mut targets = Vec::new();
    let mut aliases = hashbrown::HashMap::new();
    for name in only_wrappers {
        let real = storage.retain(format!("__real_{name}")).as_str();
        actions.insert(real, (Some((storage.retain(name.clone()).as_str(), 0)), usize::MAX));
    }
    for (name, original, wrapper, target, weak, split) in wrapped {
        let target = if let Some(target) = target {
            target
        } else {
            let mut bytes = b"\0asm\x01\0\0\0".to_vec();
            let types = &objects[original.0].type_info;
            let ty = function_type_index(objects, original)?;
            // One type is enough, unless it names others.
            let (mut p, ty) = match types.plain(ty) {
                Some(plain) => ([&[1], plain].concat(), 0),
                None => (types.section()?, ty),
            };
            section(&mut bytes, 1, &p);
            p.clear();
            uint(&mut p, 2);
            name_write(&mut p, "env");
            name_write(&mut p, &wrapper);
            p.push(0);
            uint(&mut p, ty);
            name_write(&mut p, "env");
            name_write(&mut p, "__linear_memory");
            p.push(2);
            uint(&mut p, if objects[original.0].memory64 { 4 } else { 0 });
            uint(&mut p, 0);
            section(&mut bytes, 2, &p);
            p.clear();
            name_write(&mut p, "linking");
            p.extend([2, 8]);
            let symbols = vec![1, 0, 0x10, 0];
            blob(&mut p, &symbols);
            section(&mut bytes, 0, &p);
            let index = objects.len();
            objects.push(crate::parse::parse(format!("{MISSING_WRAPPER}{name}>"), storage.retain(bytes))?);
            active.push(true);
            (index, 0)
        };
        ensure!(objects[target.0].symbols[target.1].kind == 0, "wrapper is not a function: {wrapper}");
        let real = storage.retain(format!("__real_{name}")).as_str();
        let original_rank = objects[original.0].symbol_ranks.get(original.1).copied().unwrap_or(usize::MAX);
        let wrapper = storage.retain(wrapper).as_str();
        let visibility = objects[target.0].symbols[target.1].flags & 4;
        // The link makes these functions and binds them by name, so __real_
        // of one is a reference to that name, not an alias of the reference.
        let made = matches!(name.as_str(), "__wasm_call_ctors" | "__wasm_init_tls" | "__wasm_apply_data_relocs");
        if made && !relocatable && objects[original.0].symbols[original.1].undefined() {
            let hidden = objects[original.0].symbols[original.1].flags & 4;
            actions.insert(real, (Some((storage.retain(name.clone()).as_str(), hidden)), original_rank));
            renames.insert(name.as_str(), wrapper);
            targets.push((name.as_str(), wrapper, target));
            let rank = objects[target.0].symbol_ranks.get(target.1).copied().unwrap_or(usize::MAX);
            actions.insert(name.as_str(), (Some((wrapper, visibility)), rank));
            continue;
        }
        // As in wasm-ld, a later --wrap's __real_ mapping overrides an earlier wrap of that name.
        actions.insert(real, (None, original_rank));
        // __real_ of a variant that lost reaches its trap (see the frontend),
        // and the definition that won keeps the name: there is no alias.
        if !split {
            let mut alias = objects[original.0].symbols[original.1].clone();
            alias.name = real;
            if let Some(weak) = weak {
                alias.flags = alias.flags & !3 | weak as u32;
                for &(oi, si) in named.of(objects, active, &names, real) {
                    let s = &mut objects[oi].symbols[si];
                    if s.undefined() {
                        s.flags = s.flags & !3 | weak as u32;
                    }
                }
            }
            let alias_ref = (original.0, objects[original.0].symbols.len());
            objects[original.0].initializer_symbols.take();
            objects[original.0].symbols.push(alias);
            if let Some(&rank) = objects[original.0].symbol_ranks.get(original.1) {
                objects[original.0].symbol_ranks.resize(alias_ref.1, usize::MAX);
                objects[original.0].symbol_ranks.push(rank);
            }
            defs.insert(real, alias_ref);
            aliases.insert(name.as_str(), alias_ref);
        }
        actions.insert(
            name.as_str(),
            (Some((wrapper, visibility)), objects[target.0].symbol_ranks.get(target.1).copied().unwrap_or(usize::MAX)),
        );
        renames.insert(name.as_str(), wrapper);
        if !split {
            defs.insert(storage.retain(name.clone()), target);
        }
        targets.push((name.as_str(), wrapper, target));
    }
    // A wrapper that is wrapped itself keeps only its alias under its own
    // name: --wrap moves the other symbols of that name on.
    for (name, wrapper, target) in &mut targets {
        if let Some(&alias) = aliases.get(*wrapper) {
            if defs.get(name) == Some(&*target) {
                defs.insert(storage.retain((*name).to_owned()), alias);
            }
            *target = alias;
        }
    }
    // The references a wrapper's name keys are those renamed from the
    // wrapped name, so that key wins over a lookup of the wrapper itself.
    for (_, wrapper, target) in targets {
        defs.insert(wrapper, target);
    }
    for (i, object) in objects.iter_mut().enumerate() {
        if !active[i] {
            continue;
        }
        // Wrapping redirects a reference to a different symbol. Its original
        // import attributes do not constrain the wrapper, which may itself be
        // a host import. The __real_ alias still carries the original spelling.
        object.import_constraints.retain(|&si| !renames.contains_key(object.symbols[si].name));
        for (si, s) in object.symbols.iter_mut().enumerate() {
            if !s.local()
                && !kept.contains(&(i, si))
                && let Some(&(wrapper, rank)) = actions.get(s.name)
            {
                if let Some((wrapper, visibility)) = wrapper {
                    if s.undefined() {
                        // Nor does its visibility apply to the wrapper.
                        s.flags = s.flags & !4 | visibility;
                        object.redirected_imports.push(si);
                    }
                    s.name = wrapper;
                }
                if let Some(slot) = object.symbol_ranks.get_mut(si) {
                    *slot = rank;
                }
            }
        }
    }
    Ok(())
}
