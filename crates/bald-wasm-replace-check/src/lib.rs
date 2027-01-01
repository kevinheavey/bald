//! What a re-placing WebAssembly patch must find unchanged to keep every
//! other input where it is: what the link makes of the replaced inputs
//! beyond their symbols' places, and the bindings other inputs have.
pub mod indices;
use bald_wasm_object::object::Object;
use bald_wasm_replace_facts::{adds_exports, bounded, customs, interface, link_facts, producers, uses};
use bald_wasm_replace_selection as selection;
use bald_wasm_replace_selection::{BindingStrength, Definers, Inputs, definitions, strengths};
use bald_wasm_replace_state::State;
use bald_wasm_types::types::InputTypes;
use hashbrown::{HashMap, HashSet};

/// The global functions and data an object defines, each with whether it
/// is a strong definition.
fn defined<'o>(object: &'o Object<'_>) -> impl Iterator<Item = (&'o str, BindingStrength)> {
    (object.symbols.iter())
        .filter(|s| s.kind <= 1 && !s.undefined() && !s.local() && !s.name.is_empty())
        .map(|s| (s.name, BindingStrength::from_weak(s.weak())))
}

/// Whether `inputs` may take the place of the `replaced` objects of
/// `state` with every other input left where it is, as a full link of
/// them would leave it; else why not.
/// `exports` are the command line's: (`--export-all`, names it exports,
/// and, with `--export-dynamic`, the names the image exports).
/// Returns the witnesses that hold, and the archive members a full link
/// would no longer select.
pub fn bindings(
    state: &State,
    replaced: &HashSet<&str>,
    inputs: &[&Object<'_>],
    (all, named, dynamic): (bool, &[&str], Option<&HashSet<&str>>),
    archives: &dyn Inputs<'_>,
) -> Result<(Vec<bald_wasm_replace_state::Witness>, HashSet<String>), String> {
    exported(all, named, state, replaced, inputs)?;
    referenced(named, state, replaced, inputs)?;
    if let Some(exports) = dynamic {
        exported_dynamic(exports, state, replaced, inputs)?;
    }
    let (old, unchanged): (Vec<_>, Vec<_>) = state.objects.iter().partition(|o| replaced.contains(o.name.as_str()));
    let mut had = selection::definers(&unchanged);
    // Archive members defining a name besides the replaced: any, and any
    // the link loaded, whose definitions all stand, used or not.
    let loaded: HashSet<&str> = unchanged.iter().map(|o| o.name.as_str()).collect();
    let had_strongly: HashSet<&str> = (old.iter().flat_map(|o| strengths(o)))
        .filter(|(_, strength)| *strength == BindingStrength::Strong)
        .map(|(name, _)| name)
        .collect();
    let members = |name: &str| {
        // An input the patch cannot search may define any name, but one a
        // strong definition had and has binds as it did.
        if !had_strongly.contains(name) && archives.unsearched().is_some() {
            return (true, true);
        }
        let others = archives.members(name);
        let others = others.iter().filter(|m| !replaced.contains(m.as_str()));
        others.fold((false, false), |(_, held), m| (true, held || loaded.contains(m.as_str())))
    };
    several(&old, inputs, &had, members)?;
    for name in old.iter().copied().flat_map(definitions) {
        had.entry(name).or_insert(selection::REPLACED);
    }
    imported(state, replaced, inputs, &had)?;
    // A link in which no input calls the constructors has each export call
    // them: the edit must neither drop the last such call nor add the first.
    let calls = |uses: &[String]| uses.iter().any(|name| name == "__wasm_call_ctors");
    if old.iter().any(|o| calls(&o.uses)) != inputs.iter().any(|o| calls(&uses(o)))
        && !unchanged.iter().any(|o| calls(&o.uses))
    {
        return Err("the edit changes whether an input calls the constructors itself".into());
    }
    selection::keeps_order(state, &old, inputs)?;
    selection::keeps_first(&old, &unchanged, inputs, &had, archives)?;
    // The witnesses of each import and member whose constructors run that
    // still hold say none goes. Without them nothing does.
    let Some(witnesses) = &state.witnesses else {
        return Err("an import, or a member with constructors or retained data, has no witness".into());
    };
    let witnesses = bald_wasm_import_witness::hold(witnesses, replaced, inputs)?;
    let retired = {
        let stays = bald_wasm_import_witness::members(&witnesses);
        lost_requests((&old, &unchanged, &stays), inputs, (all, named, dynamic), archives)?
    };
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
    // An archive member's definition the link left out counts: dead code that
    // refers to it may alone have selected the member.
    let member = |o: &&&bald_wasm_replace_state::Object| o.name.ends_with(')');
    let gone: HashSet<&str> = (old.iter().flat_map(|o| strengths(o)).map(|(name, _)| name))
        .chain(old.iter().filter(member).flat_map(|o| definitions(o)))
        .filter(|n| !now.contains(n))
        .collect();
    if changed.is_empty() && gone.is_empty() {
        return Ok((witnesses, retired));
    }
    let mut requests = inputs.iter().flat_map(|o| &o.symbols).filter(|s| s.undefined() && !s.weak()).map(|s| s.name);
    if let Some(name) = requests.find(|name| gone.contains(name)) {
        return Err(format!("the edit removes `{name}`, which it still uses"));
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
    Ok((witnesses, retired))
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
    elsewhere: &Definers<'_>,
    members: impl Fn(&str) -> (bool, bool),
) -> Result<(), String> {
    let refuse = |name: &str| Err(format!("`{name}` has several definitions for the link to choose among"));
    let mut placed = HashMap::new();
    // The state first: asking for members opens every input.
    for (name, strength) in inputs.iter().flat_map(|o| defined(o)) {
        if placed.insert(name, strength).is_some() || elsewhere.contains_key(name) {
            return refuse(name);
        }
    }
    if let Some(name) = old.iter().copied().flat_map(definitions).find(|name| elsewhere.contains_key(name)) {
        return refuse(name);
    }
    let in_member = |name: &str| members(name).0;
    // A loaded member's definition the link left out clashes still.
    let clashes = |(name, strength): &(&str, BindingStrength)| match strength {
        BindingStrength::Weak => in_member(name),
        BindingStrength::Strong => members(name).1,
    };
    let strong = |name: &str| placed.get(name) == Some(&BindingStrength::Strong);
    let mut had = old.iter().copied().flat_map(definitions);
    let clash = inputs.iter().flat_map(|o| defined(o)).find(clashes).map(|(name, _)| name);
    clash.or_else(|| had.find(|name| !strong(name) && in_member(name))).map_or(Ok(()), refuse)
}

/// What selecting a rebuilt member adds to the link, as the state would
/// record it. A name only the `old` one defined counts too: a reference the
/// edit drops may have selected the member by it.
fn record(member: &Object<'_>, old: &[&bald_wasm_replace_state::Object]) -> bald_wasm_replace_state::Object {
    let (interface, uses, weak_uses) = link_facts(member);
    let (features, disallowed) = bald_wasm_replace_facts::features(member);
    let name = bald_input_name::stable_input_name(&member.name).into_owned();
    let was = old.iter().filter(|o| o.name == name).flat_map(|o| definitions(o));
    let names: HashSet<&str> = defined(member).map(|(name, _)| name).chain(was).collect();
    let (dead, producers) = (names.into_iter().map(str::to_owned).collect(), producers(member));
    let facts =
        bald_wasm_replace_state::Object { interface, uses, weak_uses, features, disallowed, ..Default::default() };
    bald_wasm_replace_state::Object { name, dead, producers, ..facts }
}

/// Removing a request can retire an import or a member. Unused private
/// code may stay, but a constructor, an override, or a feature or producer
/// of its own cannot. Returns the members that retire.
fn lost_requests(
    (old, unchanged, stays): (&[&bald_wasm_replace_state::Object], &[&bald_wasm_replace_state::Object], &HashSet<&str>),
    inputs: &[&Object<'_>],
    (all, named, dynamic): (bool, &[&str], Option<&HashSet<&str>>),
    archives: &dyn Inputs<'_>,
) -> Result<HashSet<String>, String> {
    let mut lost: HashSet<_> = old.iter().flat_map(|o| o.uses.iter().map(String::as_str)).collect();
    if lost.is_empty() {
        return Ok(HashSet::new());
    }
    for s in inputs.iter().flat_map(|o| &o.symbols).filter(|s| s.undefined() && !s.weak()) {
        lost.remove(s.name);
    }
    if lost.is_empty() {
        return Ok(HashSet::new());
    }
    // Other inputs stay, and so do the members they request, and those a
    // witness keeps live. Batch the rest: one pass over the definitions.
    for o in unchanged.iter().filter(|o| !o.name.ends_with(')')) {
        o.uses.iter().filter(|n| o.weak_uses.binary_search(n).is_err()).for_each(|name| _ = lost.remove(name.as_str()));
    }
    // A replaced member goes like the others when nothing requests it.
    let (replaced, direct): (Vec<_>, Vec<_>) = inputs.iter().partition(|o| o.name.ends_with(')'));
    let replaced: Vec<_> = replaced.into_iter().map(|o| record(o, old)).collect();
    let unchanged: Vec<_> = unchanged.iter().copied().chain(&replaced).collect();
    let gone = selection::holds(&unchanged, &direct, &selection::definers(&unchanged), &lost, archives)?;
    let mut retiring = HashMap::new();
    let mut retired = HashSet::new();
    for member in gone.into_iter().map(|i| unchanged[i]).filter(|o| !stays.contains(o.name.as_str())) {
        if !member.interface.is_empty() {
            return Err("a member with link-time effects may no longer be selected".into());
        }
        retiring.extend(definitions(member).map(|n| (n, &member.name)));
        retired.insert(member.name.clone());
    }
    if !retired.is_empty() {
        let kept = unchanged.iter().filter(|o| !retired.contains(&o.name));
        let (features, producers): (Vec<_>, Vec<_>) = (direct.iter())
            .map(|o| (bald_wasm_replace_facts::features(o).0, producers(o)))
            .chain(kept.map(|o| (o.features.clone(), o.producers)))
            .unzip();
        let features: HashSet<String> = features.into_iter().flatten().collect();
        for member in unchanged.iter().filter(|o| retired.contains(&o.name)) {
            if member.features.iter().any(|feature| !features.contains(feature))
                || (member.producers != 0 && !producers.contains(&member.producers))
            {
                return Err("a member with a feature or producer of its own may no longer be selected".into());
            }
        }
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
        for other in old.iter().chain(&unchanged) {
            if definitions(other).any(|n| retiring.get(n).is_some_and(|owner| **owner != other.name)) {
                return Err("a member overriding another definition may no longer be selected".into());
            }
        }
    }
    Ok(retired)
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

/// `--export` accepts a name the link only refers to, as a missing weak
/// function's, and is an error for one it has not heard of: whether the edit
/// neither adds nor drops a reference to such a name (of those `named`).
fn referenced(named: &[&str], state: &State, replaced: &HashSet<&str>, inputs: &[&Object<'_>]) -> Result<(), String> {
    if named.is_empty() {
        return Ok(());
    }
    let (old, unchanged): (Vec<_>, Vec<_>) = state.objects.iter().partition(|o| replaced.contains(o.name.as_str()));
    let after: HashSet<String> = inputs.iter().flat_map(|o| uses(o)).collect();
    let before: HashSet<&str> = old.iter().flat_map(|o| &o.uses).map(String::as_str).collect();
    let changed = |name: &&&str| before.contains(**name) != after.contains(**name);
    let mut lost: Vec<&&str> = named.iter().filter(changed).collect();
    if !lost.is_empty() {
        let known: HashSet<&str> = unchanged.iter().flat_map(|o| strengths(o)).map(|(name, _)| name).collect();
        lost.retain(|name| !known.contains(**name));
    }
    match lost.first() {
        Some(name) => Err(format!("the command line exports `{name}`, to which the edit adds or drops a reference")),
        None => Ok(()),
    }
}

/// Whether the image `has` a function table or needs none, or the patch may
/// make it one: private and of a fixed size, not one that the host is to
/// see, give or grow.
pub fn own_table(opts: &bald_wasm_options::Options, has: bool) -> Result<(), String> {
    let shared = opts.table.imported() || opts.table.exported(opts.export_all) || opts.table.maximum(1).is_none();
    if shared && !has {
        return Err("the output lacks the function table its options describe".into());
    }
    Ok(())
}

/// Whether the edit, when it `needs` the function table of a module without
/// elements, can tell which table that is. Elements are the function table's
/// alone: without any, the module's one table may be one that an input
/// defines.
pub fn one_table(needs: bool, objects: &[bald_wasm_replace_state::Object]) -> Result<(), String> {
    if needs && objects.iter().any(|o| bald_wasm_replace_facts::owns_table(&o.interface)) {
        return Err("the output may lack a function table beside its inputs' own".into());
    }
    Ok(())
}

/// The largest alignment, as a power of two, of the data of `object` that
/// `segments` places.
pub fn alignment(object: &Object<'_>, segments: &[Option<indices::SegmentPlacement>]) -> u32 {
    let placed = object.data.iter().zip(segments).filter(|(_, at)| at.is_some());
    placed.map(|(chunk, _)| chunk.alignment()).max().unwrap_or(0)
}

/// Whether a patch can place `object`'s data.
pub fn placeable_data(object: &Object<'_>, opts: &bald_wasm_options::Options) -> Result<(), String> {
    if object.data_passive.iter().any(|&p| p) || object.data.iter().any(|d| d.tls) {
        return Err(format!("{} has passive or thread-local data", object.name));
    }
    plain_data(object, opts)
}

/// Whether the strings `object` has for merging end in a null, which a full
/// link requires, and its data symbols lie in its segments: absolute ones
/// have no segment to place.
fn plain_data(object: &Object<'_>, opts: &bald_wasm_options::Options) -> Result<(), String> {
    let unterminated = |di: usize| object.mergeable(di) && object.data[di].bytes.last() != Some(&0);
    if opts.module.optimize != 0 && (0..object.data.len()).any(unterminated) {
        return Err(format!("{} has an unterminated string", object.name));
    }
    if object.symbols.iter().any(|s| s.kind == 1 && s.absolute()) {
        return Err(format!("{} has an absolute symbol", object.name));
    }
    Ok(())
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
fn imported(state: &State, replaced: &HashSet<&str>, inputs: &[&Object<'_>], had: &Definers<'_>) -> Result<(), String> {
    let new: HashSet<&str> =
        inputs.iter().flat_map(|o| defined(o)).map(|(name, _)| name).filter(|n| !had.contains_key(n)).collect();
    if new.is_empty() {
        return Ok(());
    }
    let unchanged = state.objects.iter().filter(|o| !replaced.contains(o.name.as_str()));
    match unchanged.flat_map(|o| &o.uses).find(|name| new.contains(name.as_str())) {
        Some(name) => Err(format!("the edit defines `{name}`, which another input imports or leaves undefined")),
        None => Ok(()),
    }
}

/// Whether a member a patch pulls from comes with nothing but the chunks
/// used: one the link had nothing of, whether or not it extracted it,
/// brings its constructors, exports, custom sections and retained data once a definition is
/// live, and one it did not extract its COMDATs too.
pub fn pulls_chunks_alone(
    object: &Object<'_>,
    (name, record): (&str, Option<&bald_wasm_replace_state::Object>),
    state: &State,
    opts: &bald_wasm_options::Options,
) -> Result<(), String> {
    // A member first requested by an edit may change the others' order.
    if !state.ordered.is_empty() && name.ends_with(')') {
        return Err(format!("{name} may change the order of members"));
    }
    plain_data(object, opts)?;
    let live = |r: &bald_wasm_replace_state::Object| !r.functions.is_empty() || !r.data.is_empty();
    if record.is_some_and(|r| !r.name.ends_with(')') || live(r))
        || !adds_exports(object, opts)
            && object.constructors.is_empty()
            && (record.is_some() || object.comdats.is_empty())
            && !object.data_names.iter().any(|name| bounded(name))
            && customs(object).next().is_none()
    {
        return Ok(());
    }
    Err(format!("{name} would bring constructors, exports, custom sections, bounded data or COMDATs"))
}

/// A name besides `name` that `object`, the archive `member` a patch loads
/// for it, defines and the link may take from elsewhere. Even a weak
/// definition would shadow an existing one (`has`), and a name an unchanged
/// input refers to (`refs`) bound to nothing it defines. The link extracts
/// members in symbol-table order: a name the placed inputs use (`used`)
/// that an earlier member defines comes from that one.
pub fn competing<'o>(
    inputs: &dyn Inputs<'_>,
    (member, name): (&str, &str),
    object: &'o Object<'_>,
    (used, refs): (&HashSet<&str>, &HashSet<&str>),
    has: impl Fn(&str) -> bool,
) -> Option<&'o str> {
    let other = |n: &str| n != name && used.contains(n) && inputs.member(n).is_none_or(|(m, _)| m != member);
    let mut defined = object.symbols.iter().filter(|s| !s.local() && !s.undefined()).map(|s| s.name);
    defined.find(|n| has(n) || refs.contains(n) || other(n))
}

/// The names that decide whether a new member [competes](competing), gathered
/// once for all the members that a patch loads.
#[derive(Default)]
pub struct Names<'a, 's> {
    /// Those that the first `read` placed inputs refer to.
    used: HashSet<&'a str>,
    read: usize,
    /// Those that the unchanged inputs refer to.
    refs: Option<HashSet<&'s str>>,
}

impl<'a, 's> Names<'a, 's> {
    /// The names that the `placed` inputs, of which there may be more than
    /// last time, and those of `state` not `replaced` refer to.
    pub fn of<'o>(
        &mut self,
        placed: impl Iterator<Item = &'o Object<'a>>,
        (state, replaced): (&'s State, &HashSet<usize>),
    ) -> (&HashSet<&'a str>, &HashSet<&'s str>)
    where
        'a: 'o,
    {
        for object in placed.skip(self.read) {
            self.used.extend(object.symbols.iter().filter(|s| s.undefined()).map(|s| s.name));
            self.read += 1;
        }
        let refs = || {
            let unchanged = state.objects.iter().enumerate().filter(|(o, _)| !replaced.contains(o));
            unchanged.flat_map(|(_, o)| o.uses.iter().map(String::as_str)).collect()
        };
        (&self.used, self.refs.get_or_insert_with(refs))
    }
}

/// Whether `object`, the archive `member` a patch loads, would load no
/// other: it may request names only in code the patch leaves out. The link
/// or the patch has (`has`) each, or a member `loaded` offers it.
pub fn loads_no_other(
    inputs: &dyn Inputs<'_>,
    (member, object): (&str, &Object<'_>),
    has: impl Fn(&str) -> bool,
    loaded: impl Fn(&String) -> bool,
) -> Result<(), String> {
    let mut requests = object.symbols.iter().filter(|s| s.undefined() && !s.weak() && s.kind <= 1).map(|s| s.name);
    let other = requests.find(|name| {
        let members = if has(name) { Vec::new() } else { inputs.members(name) };
        !members.is_empty() && !members.iter().any(&loaded)
    });
    other.map_or(Ok(()), |name| Err(format!("{member} would load what defines {name}")))
}

/// Whether a reference to `name`, `weak` or not, by the input of `record` binds to
/// `definer`'s definition: one the input did not make before may load an
/// archive member the link had no use for, and a weak one loads none.
pub fn binds_in_place(
    inputs: &dyn Inputs<'_>,
    (name, weak): (&str, bool),
    record: Option<&bald_wasm_replace_state::Object>,
    definer: Option<&str>,
) -> bool {
    // Both lists are sorted.
    let among = |names: &[String]| names.binary_search_by(|n| n.as_str().cmp(name)).is_ok();
    if weak {
        // One an earlier patch left in the image may no longer be selected.
        return record.is_some_and(|r| among(&r.uses)) || definer.is_none_or(|d| !d.ends_with(')'));
    }
    record.is_some_and(|r| among(&r.uses) && !among(&r.weak_uses))
        || definer.is_some_and(|d| !inputs.offered_before(name, d))
}

/// Check each undefined function against its selected definition or the
/// module's actual import type, not the input's type index.
pub fn signatures<'a>(
    object: &Object<'_>,
    types: &'a InputTypes,
    imports: &HashMap<(&str, &str), u32>,
    import_types: &[u32],
    defined: impl Fn(&str) -> Option<(&'a InputTypes, u32)>,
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

/// The value of `r`, a function's address in debug section `name`: of `len`
/// bytes in its object, it was placed at `at`, filling `span`, which debug
/// ranges of the whole function cover as a full link's do. A length that
/// follows the address in `bytes`, the section's, is set.
pub fn covered(
    bytes: &mut [u8],
    name: &str,
    r: &bald_wasm_object::object::Reloc,
    (len, (at, span)): (usize, (u64, u64)),
) -> u64 {
    let field = r.offset + r.width();
    if bald_wasm_incr_fingerprint::debug_lengths(name)
        && r.addend == 0
        && let Some(length) = bald_wasm_incr_fingerprint::debug_length(bytes, field, len, span)
    {
        bytes[field..field + 4].copy_from_slice(&length);
    }
    at.wrapping_add_signed(bald_wasm_incr_fingerprint::debug_offset(r.addend, len, span))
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
    body: impl Fn(usize) -> Option<(u64, u64)>,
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
            // A function's length may follow its address.
            let end = custom.chunk.bytes.len().min(r.offset + r.width() + 4);
            let mut bytes = custom.chunk.bytes[r.offset..end].to_vec();
            let field = match (r.kind, code) {
                (8, Some(ci)) => body(ci).map(|at| {
                    let first = bald_wasm_object::object::Reloc { offset: 0, ..r.clone() };
                    covered(&mut bytes, &custom.name, &first, (object.code[ci].bytes.len(), at))
                }),
                _ => value(&r),
            };
            let field = field.ok_or("a pulled input's debug field has no value")?;
            r.write_value(&mut bytes[..r.width()], field & 0xffff_ffff).map_err(|e| e.to_string())?;
            if bytes[r.width()..] == custom.chunk.bytes[r.offset + r.width()..end] {
                bytes.truncate(r.width());
            }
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
            let ((features, disallowed), producers) = (bald_wasm_replace_facts::features(object), producers(object));
            let record = Record { name, unplaced, interface, uses, weak_uses, ..Default::default() };
            objects.push(Record { features, disallowed, producers, ..record });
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
