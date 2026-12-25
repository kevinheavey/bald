//! Activate stub dependencies without making weak references extract providers.
use bald_archive_extract::IdState;
use bald_archive_providers::{IdMemberOrder, IdProviderQueue};
use bald_wasm_names::names::Names;
use hashbrown::{HashMap, HashSet};

/// The stub symbols whose dependencies no use asked for yet, and the roots
/// met so far with their count.
pub struct Waiting {
    stubs: HashSet<String>,
    roots: HashSet<String>,
    seen: usize,
    /// Names to look at next: a stub symbol not among them has no use yet.
    changed: Vec<usize>,
    inherited: Vec<String>,
    lto_weak: usize,
    /// Any name may have changed.
    rescan: bool,
}

impl Waiting {
    pub fn new(stubs: &HashMap<String, Vec<String>>) -> Self {
        let waiting = stubs.iter().filter(|(_, dependencies)| !dependencies.is_empty());
        Self {
            stubs: waiting.map(|(name, _)| name.clone()).collect(),
            roots: HashSet::new(),
            seen: 0,
            changed: Vec::new(),
            inherited: Vec::new(),
            lto_weak: 0,
            rescan: true,
        }
    }

    /// Names that became needed or weakly referenced, or lost a provider.
    pub fn note(&mut self, names: impl IntoIterator<Item = usize>) {
        if !self.stubs.is_empty() {
            self.changed.extend(names);
        }
    }

    /// The names needed or defined were computed afresh.
    pub fn rescan(&mut self) {
        self.rescan = true;
    }
}

#[allow(clippy::too_many_arguments)]
pub fn activate(
    (stubs, waiting): (&mut HashMap<String, Vec<String>>, &mut Waiting),
    wrapped: &[String],
    (weak, lto, shared): (&HashSet<usize>, &bald_wasm_lto::lto::Lto<'_>, &HashMap<String, usize>),
    (roots, requests): (&mut Vec<String>, &mut Vec<Request>),
    names: &mut Names<'_>,
    native: &IdState,
    needed: &mut HashSet<usize>,
    extraction: &IdMemberOrder,
    queue: &mut IdProviderQueue,
) {
    // This runs for each member extracted: with nothing left to activate it
    // looks at no name. Each activated list is drained once, but retains its
    // key to continue allowing that symbol's import.
    if waiting.stubs.is_empty() {
        return;
    }
    // As in wasm-ld, a stub's dependencies apply only to a symbol that
    // stays undefined: one an archive member can still define is left
    // to extraction.
    let pending = |id: &usize| extraction.first_unselected_provider(id).is_none();
    let lto_weak = lto.weak_references();
    let undefined = |id: &usize, names: &Names<'_>| {
        !native.is_defined(*id) && !lto.has_extraction_definition(*id) && !shared.contains_key(names.get(*id))
    };
    let mut changed = std::mem::take(&mut waiting.changed);
    changed.extend(waiting.inherited.drain(..).filter_map(|name| names.find(&name)));
    if lto_weak.len() != waiting.lto_weak {
        changed.extend(lto_weak);
        waiting.lto_weak = lto_weak.len();
    }
    let is_used = |id: &usize, names: &Names<'_>| {
        needed.contains(id) && pending(id) || (weak.contains(id) || lto_weak.contains(id)) && undefined(id, names)
    };
    let mut used: Vec<usize> = if wrapped.is_empty() && !waiting.rescan {
        // Every call leaves no waiting name in use, so only these can be.
        changed.retain(|id| is_used(id, names) && waiting.stubs.contains(names.get(*id)));
        changed
    } else if wrapped.is_empty() && waiting.stubs.len() < needed.len() {
        let ids = waiting.stubs.iter().filter_map(|name| names.find(name));
        ids.filter(|id| is_used(id, names)).collect()
    } else {
        let weak = weak.iter().chain(lto_weak).filter(|id| undefined(id, names));
        needed.iter().filter(|id| pending(id)).chain(weak).copied().collect()
    };
    waiting.rescan = !wrapped.is_empty();
    let wrapped: HashSet<&str> = wrapped.iter().map(String::as_str).collect();
    while !used.is_empty() {
        let mut dependencies = Vec::new();
        // The sets above have no fixed order. Weak uses come last.
        used.sort_by_cached_key(|id| (!needed.contains(id) || !pending(id), *id));
        for id in used.drain(..) {
            let name = names.get(id);
            let real = name.strip_prefix("__real_").filter(|name| wrapped.contains(name));
            // `__real_` of a defined name is that definition, not the stub.
            if real.and_then(|real| names.find(real)).is_some_and(|id| !undefined(&id, names) || !pending(&id)) {
                continue;
            }
            let name = real.unwrap_or(name);
            if waiting.stubs.remove(name)
                && let Some(pending) = stubs.get_mut(name)
            {
                requests.extend(pending.iter().map(|dependency| (name.to_owned(), dependency.clone())));
                dependencies.append(pending);
            }
        }
        if dependencies.is_empty() {
            break;
        }
        waiting.roots.extend(roots[waiting.seen..].iter().cloned());
        for name in dependencies {
            let id = names.intern(&name);
            if !waiting.roots.contains(&name) {
                waiting.roots.insert(name.clone());
                roots.push(name);
            }
            // Only these can ask for more.
            if !native.is_defined(id) && !lto.has_extraction_definition(id) && needed.insert(id) {
                queue.push(extraction, id);
                if pending(&id) {
                    used.push(id);
                }
            }
        }
        waiting.seen = roots.len();
    }
}

/// A stub symbol a link used, and a dependency it asked for.
pub type Request = (String, String);

/// Drop the roots only stub symbols asked for whose every use LTO removed:
/// wasm-ld reads stub libraries against the symbols LTO leaves.
pub fn retire(
    opts: &bald_wasm_options::Options,
    lto: &bald_wasm_lto::lto::Lto<'_>,
    mut requests: Vec<Request>,
    (objects, active): (&[bald_wasm_object::object::Object<'_>], &[bool]),
    roots: &mut Vec<String>,
) {
    if requests.is_empty() || lto.input_count() == 0 || !opts.wrap.is_empty() {
        return;
    }
    let mut used = HashSet::new();
    for (object, _) in objects.iter().zip(active).filter(|(_, active)| **active) {
        for symbol in object.symbols.iter().filter(|s| s.undefined()) {
            used.insert(symbol.name);
            // A stub may go by the import's name (`inherit`).
            if symbol.kind == 0 {
                used.insert(object.imports[symbol.index as usize].name);
            }
        }
    }
    let mut kept: HashSet<String> = opts.exports.iter().cloned().collect();
    kept.extend(opts.module.entry.as_deref().map(str::to_owned));
    let requested: HashSet<String> = requests.iter().map(|(_, dependency)| dependency.clone()).collect();
    // A kept dependency may be a stub symbol with its own.
    loop {
        let before = requests.len();
        requests.retain(|(stub, dependency)| {
            let live = used.contains(stub.as_str()) || kept.contains(stub);
            if live {
                kept.insert(dependency.clone());
            }
            !live
        });
        if requests.len() == before {
            break;
        }
    }
    roots.retain(|root| kept.contains(root) || !requested.contains(root));
}

/// Stub spellings can name an explicit import field instead of its IR symbol.
pub fn inherit(
    stubs: &mut HashMap<String, Vec<String>>,
    waiting: &mut Waiting,
    object: &bald_wasm_object::object::Object<'_>,
) {
    if stubs.is_empty() {
        return;
    }
    for symbol in object.symbols.iter().filter(|s| s.kind == 0 && s.undefined()) {
        if !stubs.contains_key(symbol.name)
            && let Some(dependencies) = stubs.get(object.imports[symbol.index as usize].name).cloned()
        {
            if !dependencies.is_empty() {
                waiting.stubs.insert(symbol.name.to_owned());
                waiting.inherited.push(symbol.name.to_owned());
            }
            stubs.insert(symbol.name.to_owned(), dependencies);
        }
    }
}

/// LTO may create libcalls only after optimizing away their stub dependencies.
pub fn preserve_runtime(
    lto: &bald_wasm_lto::lto::Lto<'_>,
    stubs: &mut HashMap<String, Vec<String>>,
    roots: &mut Vec<String>,
) -> anyhow::Result<bool> {
    if stubs.is_empty() {
        return Ok(false);
    }
    let before = roots.len();
    for name in lto.runtime_libcalls()? {
        if let Some(dependencies) = stubs.get_mut(&name) {
            for dependency in dependencies.drain(..) {
                if !roots.contains(&dependency) {
                    roots.push(dependency);
                }
            }
        }
    }
    Ok(roots.len() != before)
}

/// Keep the original IR binding even when optimization removes its only use.
/// These declarations retire with the generated objects on the next LTO round.
pub fn strong_references<'a>(
    lto: &bald_wasm_lto::lto::Lto<'_>,
    objects: &[bald_wasm_object::object::Object<'a>],
    active: &[bool],
) -> Vec<bald_wasm_object::object::Object<'a>> {
    let mut strong: HashSet<&[u8]> = lto
        .input_symbols()
        .flatten()
        .filter(|(_, flags)| flags & 0x700 == 0x400)
        .map(|(name, _)| name.as_ref())
        .collect();
    let mut declarations = Vec::new();
    for (object, _) in objects.iter().zip(active).filter(|(_, active)| **active) {
        let symbols: Vec<_> = object
            .symbols
            .iter()
            .filter(|s| s.undefined() && s.weak() && !s.local() && strong.remove(s.name.as_bytes()))
            .collect();
        if symbols.is_empty() {
            continue;
        }
        let mut proxy = bald_wasm_object::object::Object {
            name: format!("<LTO strong references {}>", object.name),
            memory64: object.memory64,
            type_info: object.type_info.clone(),
            ..Default::default()
        };
        for symbol in symbols {
            let mut symbol = symbol.clone();
            symbol.flags &= !1;
            let (source, target) = match symbol.kind {
                0 => (&object.imports, &mut proxy.imports),
                2 => (&object.globals, &mut proxy.globals),
                4 => (&object.tag_imports, &mut proxy.tag_imports),
                5 => (&object.tables, &mut proxy.tables),
                _ => {
                    proxy.symbols.push(symbol);
                    continue;
                }
            };
            let import = source[symbol.index as usize].clone();
            symbol.index = target.len() as u32;
            target.push(import);
            proxy.symbols.push(symbol);
        }
        declarations.push(proxy);
    }
    declarations
}

/// COMDAT ownership is decided when a module joins, before following its refs.
pub fn comdat_order(lto: &bald_wasm_lto::lto::Lto<'_>, order: &[usize], first: &mut HashMap<String, Option<usize>>) {
    if first.is_empty() {
        return;
    }
    let inputs: Vec<_> = lto.input_symbols().collect();
    let mut seen = HashSet::new();
    for &input in order {
        for (name, flags) in inputs[input] {
            if !matches!(flags & 0x700, 0x400 | 0x500)
                && let Ok(name) = std::str::from_utf8(name)
                && first.get(name).is_some_and(Option::is_some)
                && seen.insert(name)
                && flags & bald_llvm_wasm_metadata::wasm_metadata::COMDAT != 0
            {
                first.insert(name.to_owned(), Some(input));
            }
        }
    }
}
