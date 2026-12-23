//! What a re-placing WebAssembly patch must find unchanged to keep every
//! other input where it is: what the link makes of the replaced inputs
//! beyond their symbols' places, and the bindings other inputs have.
pub mod indices;
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_replace_state::State;
use hashbrown::{HashMap, HashSet};

fn hash(parts: &[&[u8]]) -> u64 {
    let mut bytes = Vec::new();
    for part in parts {
        bytes.extend((part.len() as u64).to_le_bytes());
        bytes.extend_from_slice(part);
    }
    twox_hash::XxHash3_128::oneshot(&bytes) as u64
}

/// Whether the link bounds data segment `name` with `__start_` and
/// `__stop_` symbols: a C identifier.
pub fn bounded(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The link's inputs, as a patch may pull from them.
pub trait Inputs<'a> {
    /// The direct input the state records under a stable name: (path, bytes).
    fn open(&self, name: &str) -> Option<(String, &'a [u8])>;
    /// The archive member that defines `symbol`, from the first archive
    /// that does: (its stable name, bytes).
    fn member(&self, symbol: &str) -> Option<(String, &'a [u8])>;
    /// Every archive member that defines `symbol`, by stable name.
    fn members(&self, symbol: &str) -> Vec<String>;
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

/// The object's constructors (priority and function), the exports it
/// names itself and their functions, its data in [`bounded`] segments (by
/// size and alignment), its custom sections and its explicitly named
/// imports, hashed and sorted: a patch places none of them anew.
pub fn interface(object: &Object<'_>) -> Vec<u64> {
    let name = |symbol: usize| object.symbols.get(symbol).map_or("", |s| s.name).as_bytes();
    let constructors = object.constructors.iter().enumerate().map(|(ordinal, &(priority, symbol))| {
        // Sorting the interface must not erase the input and tie order.
        hash(&[b"ctor", object.name.as_bytes(), &ordinal.to_le_bytes(), &priority.to_le_bytes(), name(symbol)])
    });
    let function =
        |i| object.symbols.iter().find(|s| s.kind == 0 && !s.undefined() && s.index == i).map_or("", |s| s.name);
    let exports = (object.exports.iter()).map(|(e, i)| hash(&[b"export", e.as_bytes(), function(*i).as_bytes()]));
    // WASM_SYM_EXPORTED.
    let exported = (object.symbols.iter())
        .filter(|s| !s.undefined() && s.flags & 0x20 != 0)
        .map(|s| hash(&[b"exported", s.name.as_bytes()]));
    // Bounded data keeps its unit: its order among the section's is the units'.
    let unit = bald_input_name::stable_input_name(&object.name);
    let bounded =
        (object.data.iter().zip(&object.data_names)).filter(|(_, name)| bounded(name)).map(|(chunk, name)| {
            let (len, align) = ((chunk.bytes.len() as u64).to_le_bytes(), [chunk.alignment() as u8]);
            hash(&[b"bounded", unit.as_bytes(), name.as_bytes(), &len, &align])
        });
    // A patch writes neither custom sections (other than DWARF, which it
    // rewrites itself) nor imports: an edit to either must link in full.
    let custom = (object.custom.iter())
        .filter(|c| {
            !c.name.starts_with(".debug_")
                && !c.name.starts_with("reloc.")
                && !matches!(c.name.as_str(), "linking" | "name" | "producers" | "target_features")
        })
        .map(|c| hash(&[b"custom", c.name.as_bytes(), c.chunk.bytes]));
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
    // Nor does it write TAG or export a tag: one the edit defines or drops links in full.
    let tags =
        (object.symbols.iter().filter(|s| s.kind == 4 && !s.undefined())).map(|s| hash(&[b"tag", s.name.as_bytes()]));
    // Code that indexes a table32 decides a wasm64 output's table width.
    let indexes = |chunk| object.relocs(chunk).iter().any(|r| matches!(r.kind, 6 | 20));
    let table32 = (object.memory64 && object.table_types.iter().any(|ty| !ty.wide) && object.code.iter().any(indexes))
        .then(|| hash(&[b"table32", unit.as_bytes()]));
    let mut items: Vec<u64> = (constructors.chain(exports).chain(exported).chain(bounded))
        .chain(custom)
        .chain(imports)
        .chain(globals)
        .chain(tags)
        .chain(table32)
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

/// The target features the object uses.
pub fn used_features(object: &Object<'_>) -> Vec<String> {
    use bald_wasm_object::object::FeaturePolicy;
    (object.features.iter()).filter(|(policy, _)| *policy == FeaturePolicy::Used).map(|(_, f)| f.clone()).collect()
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BindingStrength {
    Weak,
    Strong,
}

impl BindingStrength {
    fn from_weak(weak: bool) -> Self {
        if weak { Self::Weak } else { Self::Strong }
    }
}

/// The global functions and data an object defines, each with whether it
/// is a strong definition.
fn defined<'o>(object: &'o Object<'_>) -> impl Iterator<Item = (&'o str, BindingStrength)> {
    (object.symbols.iter())
        .filter(|s| s.kind <= 1 && !s.undefined() && !s.local() && !s.name.is_empty())
        .map(|s| (s.name, BindingStrength::from_weak(s.weak())))
}

/// The global names an object's record places, each with whether it is a
/// strong definition.
fn strengths(o: &bald_wasm_replace_state::Object) -> impl Iterator<Item = (&str, BindingStrength)> {
    let functions =
        o.functions.iter().filter(|f| !f.local).map(|f| (f.name.as_str(), BindingStrength::from_weak(f.weak)));
    functions.chain(o.data.iter().filter(|d| !d.local).map(|d| (d.name.as_str(), BindingStrength::from_weak(d.weak))))
}

/// Whether `inputs` may take the place of the `replaced` objects of
/// `state` with every other input left where it is, as a full link of
/// them would leave it; else why not.
/// `exports` are the command line's: (`--export-all`, names it exports,
/// and, with `--export-dynamic`, the names the image exports).
pub fn bindings(
    state: &State,
    replaced: &HashSet<&str>,
    inputs: &[&Object<'_>],
    has_imports: bool,
    (all, named, dynamic): (bool, &[&str], Option<&HashSet<&str>>),
    archives: &dyn Inputs<'_>,
) -> Result<Option<Vec<bald_wasm_replace_state::Witness>>, String> {
    exported(all, named, state, replaced, inputs)?;
    if let Some(exports) = dynamic {
        exported_dynamic(exports, state, replaced, inputs)?;
    }
    let (old, unchanged): (Vec<_>, Vec<_>) = state.objects.iter().partition(|o| replaced.contains(o.name.as_str()));
    let mut had: HashSet<&str> = unchanged.iter().copied().flat_map(definitions).collect();
    // Archive members defining a name besides the replaced: any, and any
    // the link loaded, whose definitions all stand, used or not.
    let loaded: HashSet<&str> = unchanged.iter().map(|o| o.name.as_str()).collect();
    let members = |name: &str| {
        let others = archives.members(name);
        let others = others.iter().filter(|m| !replaced.contains(m.as_str()));
        others.fold((false, false), |(_, held), m| (true, held || loaded.contains(m.as_str())))
    };
    several(&old, inputs, &had, members)?;
    had.extend(old.iter().copied().flat_map(definitions));
    imported(state, replaced, inputs, &had)?;
    // With witnesses for each import and member whose constructors run,
    // those that still hold say none goes.
    let witnesses =
        state.witnesses.as_deref().map(|w| bald_wasm_import_witness::hold(w, replaced, inputs)).transpose()?;
    {
        let stays = witnesses.as_deref().map(bald_wasm_import_witness::members).unwrap_or_default();
        let defined = (has_imports && witnesses.is_none()).then_some(&had);
        lost_requests((&old, &unchanged, &stays), inputs, defined, (all, named, dynamic))?;
    }
    let mut before: Vec<u64> = old.iter().flat_map(|o| o.interface.iter().copied()).collect();
    let mut after: Vec<u64> = inputs.iter().flat_map(|o| interface(o)).collect();
    before.sort_unstable();
    after.sort_unstable();
    if before != after {
        return Err("the edit changes constructors, exports or data a section's bounds hold".into());
    }
    // A full link refuses a name that is a function in one input and data
    // in another: one the edit turns from either to the other links in full.
    let functions = old.iter().flat_map(|o| o.functions.iter().filter(|f| !f.local).map(|f| (f.name.as_str(), true)));
    let kinds: HashMap<&str, bool> = functions
        .chain(old.iter().flat_map(|o| o.data.iter().filter(|d| !d.local).map(|d| (d.name.as_str(), false))))
        .collect();
    let mut symbols = inputs.iter().flat_map(|o| &o.symbols).filter(|s| s.kind <= 1 && !s.undefined() && !s.local());
    if let Some(s) = symbols.find(|s| kinds.get(s.name).is_some_and(|&function| function != (s.kind == 0))) {
        return Err(format!("the edit turns `{}` from a function into data or back", s.name));
    }
    // Whether each name the replaced inputs define has a strong
    // definition among them, before and after.
    let mut strong: HashMap<&str, (bool, bool)> = HashMap::new();
    for o in &old {
        for (name, strength) in strengths(o) {
            strong.entry(name).or_default().0 |= strength == BindingStrength::Strong;
        }
    }
    for (name, strength) in inputs.iter().flat_map(|o| defined(o)) {
        let seen = &mut strong.entry(name).or_default().1;
        if strength == BindingStrength::Strong && *seen {
            return Err(format!("the edit defines `{name}` strongly twice"));
        }
        *seen |= strength == BindingStrength::Strong;
    }
    // A name another input defines binds to a strong definition if there is
    // one; one the edit stops defining must not be another input's to use.
    let now: HashSet<&str> = inputs.iter().flat_map(|o| defined(o)).map(|(name, _)| name).collect();
    // A name the edit newly defines, even weakly, can take over from
    // another input's weak definition that comes later.
    let mut changed: HashSet<&str> = strong.iter().filter(|(_, (a, b))| a != b).map(|(&name, _)| name).collect();
    // (Its copies the link left out count: they keep their place.)
    let had_names: HashSet<&str> = old.iter().flat_map(|o| definitions(o)).collect();
    changed.extend(now.iter().filter(|name| !had_names.contains(*name)));
    let gone: HashSet<&str> =
        old.iter().flat_map(|o| strengths(o)).map(|(name, _)| name).filter(|n| !now.contains(n)).collect();
    if changed.is_empty() && gone.is_empty() {
        return Ok(witnesses);
    }
    for o in &unchanged {
        // Its copies the link left out (a COMDAT another input's won) too.
        let mut defines = definitions(o);
        if let Some(name) = defines.find(|name| changed.contains(name) || gone.contains(name)) {
            return Err(format!("the edit changes which definition of `{name}` another input binds to"));
        }
        if let Some(name) = o.uses.iter().find(|name| gone.contains(name.as_str())) {
            return Err(format!("the edit removes `{name}`, which another input uses"));
        }
    }
    Ok(witnesses)
}

/// The link chooses among several definitions of a name by strength, input
/// order, COMDAT and archive member selection, which the state does not
/// keep: a name the edit defines, or the replaced inputs defined, that
/// another input defines too (live or left out, `elsewhere`) links in full.
/// So does a weak one an archive member defines, or a strong one a member
/// the link loaded defines (`members`: whether any other member does, and
/// a loaded one), as members record no definitions they left out and a
/// loaded member's clash all the same; and a member's copy of one the
/// replaced inputs defined: it may win unless the edit defines it strongly.
fn several(
    old: &[&bald_wasm_replace_state::Object],
    inputs: &[&Object<'_>],
    elsewhere: &HashSet<&str>,
    members: impl Fn(&str) -> (bool, bool),
) -> Result<(), String> {
    let in_member = |name: &str| members(name).0;
    let mut placed = HashMap::new();
    for (name, strength) in inputs.iter().flat_map(|o| defined(o)) {
        let twice = placed.insert(name, strength).is_some();
        // A loaded member's definition the link left out clashes still.
        let member = match strength {
            BindingStrength::Weak => in_member(name),
            BindingStrength::Strong => members(name).1,
        };
        if twice || elsewhere.contains(name) || member {
            return Err(format!("`{name}` has several definitions for the link to choose among"));
        }
    }
    let strong = |name: &str| placed.get(name) == Some(&BindingStrength::Strong);
    match old.iter().copied().flat_map(definitions).find(|n| elsewhere.contains(n) || (!strong(n) && in_member(n))) {
        Some(name) => Err(format!("`{name}` has several definitions for the link to choose among")),
        None => Ok(()),
    }
}

/// The global names an object's record says it defines, placed or left
/// out (for an archive member, those left out that another input uses).
fn definitions(o: &bald_wasm_replace_state::Object) -> impl Iterator<Item = &str> {
    strengths(o).map(|(name, _)| name).chain(o.dead.iter().chain(&o.bound).map(String::as_str))
}

/// Removing a request can retire an import or a member. Unused private
/// code may stay, but a constructor or an override cannot.
fn lost_requests(
    (old, unchanged, stays): (&[&bald_wasm_replace_state::Object], &[&bald_wasm_replace_state::Object], &HashSet<&str>),
    inputs: &[&Object<'_>],
    defined: Option<&HashSet<&str>>,
    (all, named, dynamic): (bool, &[&str], Option<&HashSet<&str>>),
) -> Result<(), String> {
    let mut lost: HashSet<_> = old.iter().flat_map(|o| o.uses.iter().map(String::as_str)).collect();
    if lost.is_empty() {
        return Ok(());
    }
    for s in inputs.iter().flat_map(|o| &o.symbols).filter(|s| s.undefined() && !s.weak()) {
        lost.remove(s.name);
    }
    if lost.is_empty() {
        return Ok(());
    }
    if defined.is_some_and(|had| lost.iter().any(|n| !had.contains(n))) {
        return Err("the edit may remove a function import".into());
    }
    // A full link drops what only the edit's inputs reached, and imports
    // that only it calls: a name nothing else refers to may lead to one.
    if defined.is_some() {
        let used: HashSet<&str> = unchanged.iter().flat_map(|o| o.uses.iter().map(String::as_str)).collect();
        if let Some(name) = lost.iter().find(|name| !used.contains(*name)) {
            return Err(format!("the edit stops using `{name}`, which may alone reach an import"));
        }
    }
    // Other inputs stay, and so do the members they request, and those a
    // witness keeps live. Batch the rest: one pass over the definitions.
    for o in unchanged.iter().filter(|o| !o.name.ends_with(')')) {
        o.uses.iter().filter(|n| !o.weak_uses.contains(n)).for_each(|name| _ = lost.remove(name.as_str()));
    }
    let members = unchanged.iter().filter(|o| o.name.ends_with(')') && !stays.contains(o.name.as_str()));
    let mut going: Vec<_> = members.copied().filter(|o| strengths(o).any(|(n, _)| lost.contains(n))).collect();
    if !going.is_empty() {
        let undefined = inputs.iter().flat_map(|o| &o.symbols).filter(|s| s.undefined() && !s.weak()).map(|s| s.name);
        going.extend(alone_requested(&going, unchanged, stays, undefined.chain(named.iter().copied())));
    }
    let mut retiring = HashMap::new();
    for member in going {
        if !member.interface.is_empty() {
            return Err("a member with link-time effects may no longer be selected".into());
        }
        retiring.extend(strengths(member).map(|(n, _)| (n, &member.name)));
    }
    // A full link no longer exports what a member it stops selecting defined.
    let exported = |n: &&str| named.contains(n) || dynamic.is_some_and(|e| e.contains(n));
    if (all && !retiring.is_empty()) || retiring.keys().any(exported) {
        return Err("a member whose definitions are exported may no longer be selected".into());
    }
    if !retiring.is_empty() {
        // A weak reference requests no member: one the link no longer
        // selects leaves it unresolved.
        let weak = inputs.iter().flat_map(|o| &o.symbols).filter(|s| s.undefined() && s.weak()).map(|s| s.name);
        let mut weak = unchanged.iter().flat_map(|o| o.weak_uses.iter().map(String::as_str)).chain(weak);
        if let Some(name) = weak.find(|name| retiring.contains_key(name)) {
            return Err(format!("a member defining `{name}`, which is referred to weakly, may no longer be selected"));
        }
        for other in old.iter().chain(unchanged) {
            if definitions(other).any(|n| retiring.get(n).is_some_and(|owner| **owner != other.name)) {
                return Err("a member overriding another definition may no longer be selected".into());
            }
        }
    }
    Ok(())
}

/// The members among `unchanged` that only the members `going` request,
/// themselves or through others: not the inputs, `stays` or `names`.
fn alone_requested<'o>(
    going: &[&'o bald_wasm_replace_state::Object],
    unchanged: &[&'o bald_wasm_replace_state::Object],
    stays: &HashSet<&str>,
    names: impl Iterator<Item = &'o str>,
) -> Vec<&'o bald_wasm_replace_state::Object> {
    let member = |o: &bald_wasm_replace_state::Object| o.name.ends_with(')');
    let mut definers: HashMap<&str, &bald_wasm_replace_state::Object> = HashMap::new();
    for &o in unchanged.iter().filter(|o| member(o)) {
        strengths(o).for_each(|(name, _)| _ = definers.entry(name).or_insert(o));
    }
    let requests = |o: &'o bald_wasm_replace_state::Object| {
        let weak: HashSet<&str> = o.weak_uses.iter().map(String::as_str).collect();
        o.uses.iter().map(String::as_str).filter(move |name| !weak.contains(name))
    };
    // Every member that `names` lead to, but for those in `seen`.
    let reach = |mut names: Vec<&'o str>, seen: &mut HashSet<&'o str>| {
        let mut reached = Vec::new();
        while let Some(name) = names.pop() {
            if let Some(&o) = definers.get(name).filter(|o| seen.insert(o.name.as_str())) {
                reached.push(o);
                names.extend(requests(o));
            }
        }
        reached
    };
    let (mut kept, mut seen) = (HashSet::new(), going.iter().map(|o| o.name.as_str()).collect());
    let staying = unchanged.iter().copied().filter(|o| !member(o) || stays.contains(o.name.as_str()));
    reach(names.chain(staying.flat_map(requests)).collect(), &mut kept);
    let mut alone = reach(going.iter().copied().flat_map(requests).collect(), &mut seen);
    alone.retain(|o| !kept.contains(o.name.as_str()) && !stays.contains(o.name.as_str()));
    alone
}

/// Whether the names the `replaced` objects of `state` define and those
/// `inputs` define differ in none the command line exports (`all` of them,
/// or those `named`): a patch neither adds nor drops an export.
fn exported(
    all: bool,
    named: &[&str],
    state: &State,
    replaced: &HashSet<&str>,
    inputs: &[&Object<'_>],
) -> Result<(), String> {
    if !all && named.is_empty() {
        return Ok(());
    }
    let before: HashSet<&str> = (state.objects.iter())
        .filter(|o| replaced.contains(o.name.as_str()))
        .flat_map(|o| strengths(o).map(|(name, _)| name))
        .collect();
    let after: HashSet<&str> = inputs.iter().flat_map(|o| defined(o)).map(|(name, _)| name).collect();
    let mut differ = before.symmetric_difference(&after).copied();
    match differ.find(|name| all || named.contains(name)) {
        Some(name) => Err(format!("the command line exports `{name}`, which the edit adds or removes")),
        None => Ok(()),
    }
}

/// With `--export-dynamic` the link exports every global definition not
/// hidden: whether the names the `replaced` objects defined that the image
/// `exports` are those `inputs` define and do not hide.
fn exported_dynamic(
    exports: &HashSet<&str>,
    state: &State,
    replaced: &HashSet<&str>,
    inputs: &[&Object<'_>],
) -> Result<(), String> {
    let before: HashSet<&str> = (state.objects.iter())
        .filter(|o| replaced.contains(o.name.as_str()))
        .flat_map(|o| strengths(o).map(|(name, _)| name))
        .filter(|name| exports.contains(name))
        .collect();
    // Not WASM_SYM_VISIBILITY_HIDDEN, or WASM_SYM_EXPORTED.
    let after: HashSet<&str> = (inputs.iter().flat_map(|o| o.symbols.iter()))
        .filter(|s| s.kind <= 1 && !s.undefined() && !s.local() && !s.name.is_empty())
        .filter(|s| s.flags & 0x4 == 0 || s.flags & 0x20 != 0)
        .map(|s| s.name)
        .collect();
    // Another input's definition of a name (a COMDAT's copy) exports it either way.
    let others: HashSet<&str> = (state.objects.iter())
        .filter(|o| !replaced.contains(o.name.as_str()))
        .flat_map(|o| strengths(o).map(|(name, _)| name).chain(o.dead.iter().map(String::as_str)))
        .collect();
    match before.symmetric_difference(&after).find(|name| !others.contains(*name)) {
        Some(name) => Err(format!("--export-dynamic exports `{name}`, which the edit adds or removes")),
        None => Ok(()),
    }
}

/// Whether the edit defines no name another input uses that the link left
/// to an import or undefined: those uses would bind to the definition.
fn imported(
    state: &State,
    replaced: &HashSet<&str>,
    inputs: &[&Object<'_>],
    had: &HashSet<&str>,
) -> Result<(), String> {
    let new: HashSet<&str> =
        inputs.iter().flat_map(|o| defined(o)).map(|(name, _)| name).filter(|n| !had.contains(n)).collect();
    if new.is_empty() {
        return Ok(());
    }
    let unchanged = state.objects.iter().filter(|o| !replaced.contains(o.name.as_str()));
    match unchanged.flat_map(|o| &o.uses).find(|name| new.contains(name.as_str())) {
        Some(name) => Err(format!("the edit defines `{name}`, which another input imports or leaves undefined")),
        None => Ok(()),
    }
}

/// Check each undefined function against its selected definition or the
/// module's actual import type, not the input's type index.
pub fn signatures<'a>(
    object: &Object<'_>,
    types: &'a bald_wasm_types::types::InputTypes,
    imports: &HashMap<(&str, &str), u32>,
    import_types: &[u32],
    defined: impl Fn(&str) -> Option<(&'a bald_wasm_types::types::InputTypes, u32)>,
) -> Result<(), String> {
    for s in object.symbols.iter().filter(|s| s.kind == 0 && s.undefined()) {
        let import = object.imports.get(s.index as usize).ok_or("invalid function import")?;
        let target = defined(s.name).or_else(|| {
            let index = *imports.get(&(import.module, import.name))?;
            Some((types, *import_types.get(index as usize)?))
        });
        if let Some((other, ty)) = target
            && !object.type_info.equivalent(import.ty, other, ty)
        {
            return Err(format!("{} has a conflicting function type", s.name));
        }
    }
    Ok(())
}

/// The output type of `object`'s type `ty`: one of the image's `types`, or
/// one of `added` after them.
pub fn type_index(
    types: &bald_wasm_types::types::InputTypes,
    added: &mut Vec<Vec<u8>>,
    object: &Object<'_>,
    ty: u32,
) -> Result<u32, String> {
    if let Some(t) = (0..types.len() as u32).find(|&t| object.type_info.equivalent(ty, types, t)) {
        return Ok(t);
    }
    let shape = object.type_info.plain(ty).ok_or("a function needs a new type of a kind not re-placed")?;
    let at = match added.iter().position(|s| s.as_slice() == shape) {
        Some(at) => at,
        None => {
            added.push(shape.to_vec());
            added.len() - 1
        }
    };
    Ok((types.len() + at) as u32)
}

/// Unchanged callers, exports and table slots still name the old body
/// when a type change moves a function to a new slot.
pub fn moved<'a>(
    exports: &HashSet<u32>,
    table: &HashMap<indices::FunctionIndex, indices::TableSlot>,
    imports: u32,
    state: &State,
    replaced: &HashSet<usize>,
    moves: impl Iterator<Item = (&'a str, Option<indices::BodyIndex>, Option<indices::BodyIndex>)>,
) -> Result<HashMap<indices::FunctionIndex, indices::BodyIndex>, String> {
    let mut retarget = HashMap::new();
    let mut moved = HashSet::new();
    for (name, was, now) in moves {
        let Some(was) = was else { continue };
        if now == Some(was) {
            continue;
        }
        let index = was.function(imports);
        if exports.contains(&index.0) || table.contains_key(&index) {
            return Err(format!("`{name}` moves, which an export or table entry names"));
        }
        if let Some(now) = now {
            retarget.insert(index, now);
        }
        moved.insert(name);
    }
    if !moved.is_empty() {
        let kept = state.objects.iter().enumerate().filter(|(i, _)| !replaced.contains(i));
        if let Some(name) = kept.flat_map(|(_, o)| &o.uses).find(|n| moved.contains(n.as_str())) {
            return Err(format!("an unchanged caller still refers to the old body of `{name}`"));
        }
    }
    Ok(retarget)
}

/// The functions and data of `object` that have places, by its code
/// chunks' `bodies` and data segments' addresses (`segments`).
pub fn placed(
    object: &Object<'_>,
    bodies: &[Option<indices::Placement>],
    segments: &[Option<indices::SegmentPlacement>],
) -> (Vec<bald_wasm_replace_state::Function>, Vec<bald_wasm_replace_state::Data>) {
    use bald_wasm_replace_state::{Data, Function};
    let defined = |kind| object.symbols.iter().filter(move |s| s.kind == kind && !s.undefined() && !s.name.is_empty());
    let functions = defined(0)
        .filter_map(|s| {
            let body = bodies.get((s.index as usize).checked_sub(object.imports.len())?).copied().flatten()?;
            Some(Function { name: s.name.to_owned(), local: s.local(), weak: s.weak(), body: body.index().0 })
        })
        .collect();
    let data = defined(1)
        .filter_map(|s| {
            let base = segments.get(s.index as usize).copied().flatten()?.base();
            let read_only = object.data_names.get(s.index as usize).is_some_and(|n| n.starts_with(".rodata"));
            let (address, weak) = (base + s.offset, s.weak());
            Some(Data { name: s.name.to_owned(), local: s.local(), address, size: s.size, read_only, weak })
        })
        .collect();
    (functions, data)
}
/// Record a placed input's definition of `name`: the first, or a strong
/// one over a weak one, as the link binds the name.
pub fn bind<T>(
    map: &mut HashMap<String, (T, BindingStrength)>,
    symbol: &bald_wasm_object::object::Symbol<'_>,
    value: T,
) {
    let strength = BindingStrength::from_weak(symbol.weak());
    match map.get_mut(symbol.name) {
        Some(had) if strength == BindingStrength::Strong && had.1 == BindingStrength::Weak => *had = (value, strength),
        Some(_) => {}
        None => {
            map.insert(symbol.name.to_owned(), (value, strength));
        }
    }
}

/// A placed strong definition wins, then a kept one, then a placed weak one.
pub fn binding<T: Copy>(placed: Option<(T, BindingStrength)>, kept: impl FnOnce() -> Option<T>) -> Option<T> {
    match placed {
        Some((at, BindingStrength::Strong)) => Some(at),
        Some((at, BindingStrength::Weak)) => kept().or(Some(at)),
        None => kept(),
    }
}

/// The fields of a pulled input's debug information, which the image holds
/// as `record` says the link wrote it, that name a chunk the patch places
/// anew (`want`): where in the file each goes, and its bytes. `contents` is
/// where a debug section's contents start, `body` a body's code offset by
/// chunk, and `value` any other field's value.
pub fn pulled_debug(
    object: &Object<'_>,
    record: &bald_wasm_replace_state::Object,
    want: &(Vec<bool>, Vec<bool>),
    contents: impl Fn(&str) -> Option<usize>,
    body: impl Fn(usize) -> Option<u64>,
    mut value: impl FnMut(&bald_wasm_object::object::Reloc) -> Option<u64>,
) -> Result<Vec<(u64, Vec<u8>)>, String> {
    let debug = |name: &str| name.starts_with(".debug_") && name != ".debug_str";
    let mut records = record.customs.iter().filter(|c| debug(&c.section));
    let mut writes = Vec::new();
    for custom in object.custom.iter().filter(|c| debug(&c.name) && !c.chunk.discarded) {
        let len = custom.chunk.bytes.len() as u64;
        let at = (records.next().filter(|r| r.section == custom.name && r.len == len))
            .ok_or("a pulled input's debug records do not match it")?;
        let base = contents(&custom.name).ok_or("a debug section went")? as u64 + at.offset;
        for r in object.relocs(&custom.chunk).iter().filter(|r| r.kind != 9) {
            let Some(s) = object.symbols.get(r.index()).filter(|s| !s.undefined()) else { continue };
            let (index, code) = (s.index as usize, (s.index as usize).checked_sub(object.imports.len()));
            let new = match s.kind {
                0 => code.is_some_and(|ci| want.0.get(ci) == Some(&true)),
                1 => want.1.get(index) == Some(&true),
                _ => false,
            };
            if !new {
                continue;
            }
            let field = match r.kind {
                8 => code.and_then(&body).map(|at| at.wrapping_add_signed(r.addend)),
                _ => value(&r),
            };
            let mut bytes = vec![0; r.width()];
            let field = field.ok_or("a pulled input's debug field has no value")?;
            r.write_value(&mut bytes, field & 0xffff_ffff).map_err(|e| e.to_string())?;
            writes.push((base + r.offset as u64, bytes));
        }
    }
    Ok(writes)
}

/// A pulled input's object, placed bodies and segments, and the chunks the
/// patch places anew.
pub type Pulled<'p, 'a> = (
    &'p Object<'a>,
    &'p [Option<indices::Placement>],
    &'p [Option<indices::SegmentPlacement>],
    &'p (Vec<bool>, Vec<bool>),
);

/// Refresh only the chunks pulled into the image from an unchanged unit.
pub fn update_pull(
    objects: &mut Vec<bald_wasm_replace_state::Object>,
    unit: &str,
    (object, bodies, segments, want): Pulled<'_, '_>,
    customs: Vec<bald_wasm_replace_state::Custom>,
) {
    use bald_wasm_replace_state::Object as Record;
    let at = match objects.iter().position(|r| r.name == unit) {
        Some(at) => at,
        None => {
            let name = unit.to_string();
            let all = |n: usize| (0..n as u32).collect();
            let unplaced = (all(object.code.len()), all(object.data.len()));
            let (interface, uses, weak_uses) = link_facts(object);
            let (features, producers) = (used_features(object), producers(object));
            let record =
                Record { name, unplaced, interface, uses, weak_uses, features, producers, ..Default::default() };
            objects.push(record);
            objects.len() - 1
        }
    };
    let record = &mut objects[at];
    // A new member's debug information is placed with it.
    if !customs.is_empty() {
        record.customs = customs;
    }
    (record.functions, record.data) = placed(object, bodies, segments);
    let now: HashSet<&str> = record.functions.iter().map(|f| f.name.as_str()).collect();
    let now_data: HashSet<&str> = record.data.iter().map(|d| d.name.as_str()).collect();
    record.dead.retain(|n| !now.contains(n.as_str()) && !now_data.contains(n.as_str()));
    record.unplaced.0.retain(|&c| !want.0[c as usize]);
    record.unplaced.1.retain(|&c| !want.1[c as usize]);
}
