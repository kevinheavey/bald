//! What an object brings to a WebAssembly link beyond its symbols' places:
//! the facts a re-placing patch must find unchanged, or records.
use bald_wasm_object::object::{Custom, Object, Symbol};
use hashbrown::{HashMap, HashSet};

fn hash(parts: &[&[u8]]) -> u64 {
    let mut bytes = Vec::new();
    for part in parts {
        bytes.extend((part.len() as u64).to_le_bytes());
        bytes.extend_from_slice(part);
    }
    twox_hash::XxHash3_128::oneshot(&bytes) as u64
}

/// The object's custom sections that a link joins with other inputs' of the
/// name as they are: all but debug information, embedded bitcode (rustc's std
/// has it), which no image keeps, and what tools of the link read.
pub fn customs<'o, 'a>(object: &'o Object<'a>) -> impl Iterator<Item = &'o Custom<'a>> {
    object.custom.iter().filter(|c| {
        !c.name.starts_with(".debug_")
            && !c.name.starts_with("reloc.")
            && !matches!(c.name.as_str(), "linking" | "name" | "producers" | "target_features" | ".llvmbc" | ".llvmcmd")
    })
}

/// Whether the link bounds data segment `name` with `__start_` and
/// `__stop_` symbols: a C identifier.
pub fn bounded(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// A new archive member must not introduce exports or retained symbols.
/// The patch only places chunks reached through changed code and data.
pub fn adds_exports(object: &Object<'_>, opts: &bald_wasm_options::Options) -> bool {
    let all = opts.export_all;
    let dynamic = opts.export_dynamic;
    let optional = &opts.export_if_defined;
    !object.exports.is_empty()
        || object.symbols.iter().filter(|s| !s.undefined()).any(|s| {
            s.flags & 0xa0 != 0
                || (!s.local() && (all || (dynamic && s.flags & 4 == 0) || optional.iter().any(|name| name == s.name)))
        })
}

/// What the [`interface`] of an object that defines a table has.
fn own_table() -> u64 {
    hash(&[b"own table"])
}

/// Whether an object of this [`interface`] defines a table, which may then be
/// a module's one table in place of the link's function table.
pub fn owns_table(interface: &[u64]) -> bool {
    interface.binary_search(&own_table()).is_ok()
}

/// The object's constructors (priority and function), the exports it
/// names itself and their functions, its data in [`bounded`] segments (by
/// size and alignment), its custom sections and its explicitly named
/// imports, hashed and sorted: a patch places none of them anew. So are the
/// COMDATs another input's copy won, whose part in this the image lacks: an
/// edit that drops the other copy would bring it.
pub fn interface(object: &Object<'_>) -> Vec<u64> {
    let name = |symbol: usize| object.symbols.get(symbol).map_or("", |s| s.name).as_bytes();
    let constructors = object.constructors.iter().enumerate().map(|(ordinal, &(priority, symbol))| {
        // Sorting the interface must not erase the input and tie order.
        hash(&[b"ctor", object.name.as_bytes(), &ordinal.to_le_bytes(), &priority.to_le_bytes(), name(symbol)])
    });
    // A function has its first symbol's name. A few exports look for theirs.
    let functions = || object.symbols.iter().filter(|s| s.kind == 0 && !s.undefined());
    let names: Option<HashMap<u32, &str>> = (object.exports.len() > 8).then(|| {
        let mut names = HashMap::new();
        functions().for_each(|s| _ = names.entry(s.index).or_insert(s.name));
        names
    });
    let function = |i| match &names {
        Some(names) => names.get(&i).copied().unwrap_or_default(),
        None => functions().find(|s| s.index == i).map_or("", |s| s.name),
    };
    let exports = (object.exports.iter()).map(|(e, i)| hash(&[b"export", e.as_bytes(), function(*i).as_bytes()]));
    // WASM_SYM_EXPORTED.
    let exported = (object.symbols.iter())
        .filter(|s| !s.undefined() && s.flags & 0x20 != 0)
        .map(|s| hash(&[b"exported", s.name.as_bytes()]));
    // Bounded data keeps its unit: its order among the section's is the units'.
    let unit = bald_input_name::stable_input_name(&object.name);
    // So does each segment its order among the unit's, by the symbols in it.
    let bounded: Vec<usize> = (0..object.data.len()).filter(|&i| bounded(object.data_names[i])).collect();
    let mut within: HashMap<usize, Vec<&str>> = bounded.iter().map(|&i| (i, Vec::new())).collect();
    if !within.is_empty() {
        for s in object.symbols.iter().filter(|s| s.kind == 1 && !s.undefined()) {
            if let Some(names) = within.get_mut(&(s.index as usize)) {
                names.push(s.name);
            }
        }
    }
    let bounded = bounded.iter().enumerate().map(|(ordinal, i)| {
        let (chunk, name) = (&object.data[*i], object.data_names[*i]);
        let (len, align) = ((chunk.bytes.len() as u64).to_le_bytes(), [chunk.alignment() as u8]);
        let ordinal = ordinal.to_le_bytes();
        let mut parts = vec![&b"bounded"[..], unit.as_bytes(), name.as_bytes(), &len, &align, &ordinal];
        parts.extend(within[i].iter().map(|name| name.as_bytes()));
        hash(&parts)
    });
    // A patch writes neither custom sections (other than DWARF, which it
    // rewrites itself) nor imports: an edit to either must link in full.
    let custom = customs(object).map(|c| hash(&[b"custom", unit.as_bytes(), c.name.as_bytes(), c.chunk.bytes]));
    // WASM_SYM_EXPLICIT_NAME: an import's identity is not its symbol's name.
    let imports = (object.symbols.iter())
        .filter(|s| s.kind == 0 && s.undefined() && s.flags & 0x40 != 0)
        .filter_map(|s| object.imports.get(s.index as usize).map(|i| (s.name, i)))
        .map(|(name, i)| hash(&[b"import", name.as_bytes(), i.module.as_bytes(), i.name.as_bytes()]));
    // Globals bind by name and a patch writes no GLOBAL or IMPORT section:
    // a global's type, mutability or initializer that changes links in full.
    // The linker's own globals have the types the link's options give them.
    let synthetic = |s: &&Symbol<'_>| s.undefined() && bald_wasm_options::SyntheticGlobal::of(s.name).is_some();
    let globals = (object.symbols.iter().filter(|s| s.kind == 2 && !synthetic(s))).map(|s| {
        let i = s.index as usize;
        let (ty, init) = match i.checked_sub(object.globals.len()) {
            None => (object.globals.get(i).map(|g| g.ty), &[][..]),
            Some(d) => {
                (object.global_types.get(d).copied(), object.defined_globals.get(d).map_or(&[][..], |c| c.bytes))
            }
        };
        hash(&[b"global", s.name.as_bytes(), &ty.unwrap_or(u32::MAX).to_le_bytes(), init])
    });
    // Nor does it write a TABLE or TAG section. (The link sizes its own table.)
    let tables = object.symbols.iter().filter(|s| s.kind == 5 && s.name != "__indirect_function_table").map(|s| {
        let ty = object.table_types.get(s.index as usize).map(|t| (t.element, t.wide, t.minimum, t.maximum));
        hash(&[b"table", s.name.as_bytes(), &[u8::from(s.undefined())], format!("{ty:?}").as_bytes()])
    });
    let own_table = (object.symbols.iter())
        .any(|s| s.kind == 5 && !s.undefined() && s.name != "__indirect_function_table")
        .then(own_table);
    let tags = object.symbols.iter().filter(|s| s.kind == 4).map(|s| {
        let i = s.index as usize;
        let ty = match i.checked_sub(object.tag_imports.len()) {
            None => object.tag_imports.get(i).map(|t| t.ty),
            Some(d) => object.tags.get(d).copied(),
        };
        let ty = ty.map(|ty| object.type_info.plain(ty));
        hash(&[b"tag", s.name.as_bytes(), &[u8::from(s.undefined())], format!("{ty:?}").as_bytes()])
    });
    // Code that indexes a table32 decides a wasm64 output's table width.
    let indexes = |chunk| object.relocs(chunk).iter().any(|r| matches!(r.kind, 6 | 20));
    let table32 = (object.memory64 && object.table_types.iter().any(|ty| !ty.wide) && object.code.iter().any(indexes))
        .then(|| hash(&[b"table32", unit.as_bytes()]));
    // The state's data has an address in memory. It lists a thread-local, a
    // passive or an absolute definition among those the link left out,
    // though the link exports it: an edit that drops one links in full.
    let unaddressed = (object.symbols.iter())
        .filter(|s| s.kind == 1 && !s.undefined() && !s.local())
        .filter(|s| {
            let at = s.index as usize;
            s.absolute() || object.data_passive.get(at) == Some(&true) || object.data.get(at).is_some_and(|d| d.tls)
        })
        .map(|s| hash(&[b"unaddressed", s.name.as_bytes()]));
    let lost = object.comdats.iter().filter(|group| object.comdat_discarded(group) == Some(true));
    let lost = lost.map(|group| hash(&[b"comdat", unit.as_bytes(), group.name.as_bytes()]));
    let mut items: Vec<u64> = (constructors.chain(exports).chain(exported).chain(bounded))
        .chain(custom)
        .chain(imports)
        .chain(globals)
        .chain(tables)
        .chain(own_table)
        .chain(tags)
        .chain(table32)
        .chain(unaddressed)
        .chain(lost)
        .collect();
    items.sort_unstable();
    items
}

/// The object's [`interface`] and [`uses`], and those of the uses it makes
/// only weakly.
pub fn link_facts(object: &Object<'_>) -> (Vec<u64>, Vec<String>, Vec<String>) {
    let uses = uses(object);
    let mut weak = Vec::new();
    if object.symbols.iter().any(|s| s.undefined() && s.weak()) {
        let strong: HashSet<&str> =
            (object.symbols.iter()).filter(|s| s.undefined() && !s.weak()).map(|s| s.name).collect();
        weak = uses.iter().filter(|name| !strong.contains(name.as_str())).cloned().collect();
    }
    (interface(object), uses, weak)
}

/// The target features the object uses, and those it disallows.
pub fn features(object: &Object<'_>) -> (Vec<String>, Vec<String>) {
    use bald_wasm_object::object::FeaturePolicy;
    let (used, disallowed): (Vec<_>, Vec<_>) =
        object.features.iter().partition(|(policy, _)| *policy == FeaturePolicy::Used);
    let names = |features: Vec<&(FeaturePolicy, String)>| features.into_iter().map(|(_, name)| name.clone()).collect();
    (names(used), names(disallowed))
}

/// A hash of the object's `producers` entries, 0 for none.
pub fn producers(object: &Object<'_>) -> u64 {
    if object.producers.is_empty() {
        return 0;
    }
    let parts = object.producers.iter().flat_map(|(field, tool, version)| [field, tool, version]);
    hash(&parts.map(|part| part.as_bytes()).collect::<Vec<_>>())
}

/// The global names the object refers to and does not define.
pub fn uses(object: &Object<'_>) -> Vec<String> {
    let mut names: Vec<String> = (object.symbols.iter())
        .filter(|s| s.undefined() && !s.local() && !s.name.is_empty() && s.kind <= 1)
        .map(|s| s.name.to_owned())
        .collect();
    names.sort_unstable();
    names.dedup();
    names
}
