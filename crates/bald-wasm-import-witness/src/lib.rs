//! Witnesses that a link's function imports, and the archive members whose
//! constructors it runs, stay live. A full link keeps an import only while
//! live code calls it, and a member's constructors only while one of its
//! definitions is live; a re-placing patch keeps every import and
//! constructor the image has. For each, [`find`] records chains of
//! references from a root that the link followed, and [`hold`] checks the
//! links of each chain that lie in the units a patch replaces. While one
//! chain of each holds, a full link of the edited inputs keeps them too.
use bald_wasm_object::object::{Chunk, Object, Symbol};
use bald_wasm_replace_state::{Node, Root, Target, Witness};
use hashbrown::{HashMap, HashSet};
use std::collections::{BTreeMap, VecDeque};

type Ref = (usize, usize);

/// A chain from its root, each symbol with its node.
type Way = (Root, Vec<(Ref, Node)>);

/// Other ways to each import a witness set keeps, at most, and other
/// referrers it notes of each symbol.
const WAYS: usize = 8;

/// How a live symbol was first reached at least cost: as a root, or from
/// the symbol whose chunk refers to it, with the referring symbol's index
/// in that symbol's object (`usize::MAX`: the member it is in was selected).
#[derive(Clone, Copy)]
enum From {
    Root(Root),
    Ref(Ref, usize),
}

/// Each symbol's least cost and way in, by object and symbol index:
/// cost, the referring symbol's slot (none for a root) and its index in
/// its object (the root's kind for a root).
struct Reached {
    base: Vec<usize>,
    slots: Vec<[u32; 3]>,
}

const ROOTS: [Root; 4] = [Root::Option, Root::Export, Root::Constructor, Root::Retained];

impl Reached {
    fn new(objects: &[Object<'_>]) -> Self {
        let mut base = Vec::with_capacity(objects.len());
        let mut total = 0;
        for object in objects {
            base.push(total);
            total += object.symbols.len();
        }
        Self { base, slots: vec![[u32::MAX; 3]; total] }
    }

    fn get(&self, r: &Ref) -> Option<(u32, From)> {
        let &[cost, parent, referring] = self.slots.get(self.base[r.0] + r.1)?;
        if cost == u32::MAX {
            return None;
        }
        let from = match parent {
            u32::MAX => From::Root(ROOTS[referring as usize]),
            parent => {
                let oi = self.base.partition_point(|&b| b <= parent as usize) - 1;
                let referring = if referring == u32::MAX { usize::MAX } else { referring as usize };
                From::Ref((oi, parent as usize - self.base[oi]), referring)
            }
        };
        Some((cost, from))
    }

    fn cost(&self, r: &Ref) -> u32 {
        self.slots[self.base[r.0] + r.1][0]
    }

    fn insert(&mut self, r: Ref, (cost, from): (u32, From)) {
        let way = match from {
            From::Root(root) => [u32::MAX, ROOTS.iter().position(|&k| k == root).unwrap_or_default() as u32],
            From::Ref(parent, referring) => {
                [(self.base[parent.0] + parent.1) as u32, u32::try_from(referring).unwrap_or(u32::MAX)]
            }
        };
        self.slots[self.base[r.0] + r.1] = [cost, way[0], way[1]];
    }

    fn len(&self) -> usize {
        self.slots.len()
    }
}

struct Search<'s, 'a> {
    objects: &'s [Object<'a>],
    reached: Reached,
    queue: VecDeque<(u32, Ref)>,
}

impl Search<'_, '_> {
    /// Reach `r` at `cost`, by way of `from`, if that is cheaper than so
    /// far: a link of no cost goes first (a 0-1 breadth-first search).
    fn reach(&mut self, r: Ref, cost: u32, free: bool, from: From) {
        if self.reached.cost(&r) <= cost {
            return;
        }
        self.reached.insert(r, (cost, from));
        match free {
            true => self.queue.push_front((cost, r)),
            false => self.queue.push_back((cost, r)),
        }
    }

    /// A member's constructors and retained data, live once it is.
    fn member_roots(&self, oi: usize, live_data: &dyn Fn(usize, usize) -> bool) -> Vec<(usize, Root)> {
        let object = &self.objects[oi];
        let constructors = object.constructors.iter().map(|&(_, si)| (si, Root::Constructor));
        constructors.chain(retained(object, oi, live_data).map(|si| (si, Root::Retained))).collect()
    }
}

/// The symbols that name `object`'s retained live data.
fn retained<'o>(
    object: &'o Object<'_>,
    oi: usize,
    live: &'o dyn Fn(usize, usize) -> bool,
) -> impl Iterator<Item = usize> {
    (object.symbols.iter().enumerate())
        .filter(move |(_, s)| s.kind == 1 && !s.undefined() && !s.name.is_empty())
        .filter(move |(_, s)| {
            let di = s.index as usize;
            object.data.get(di).is_some_and(|d| d.retain && !d.discarded) && live(oi, di)
        })
        .map(|(si, _)| si)
}

/// The chunk symbol `si` of `object` defines, if a function or data.
fn chunk<'o, 'a>(object: &'o Object<'a>, si: usize) -> Option<&'o Chunk<'a>> {
    let s = object.symbols.get(si)?;
    match s.kind {
        0 => object.code.get((s.index as usize).checked_sub(object.imports.len())?),
        1 => object.data.get(s.index as usize),
        _ => None,
    }
}

/// A witness for each of `imports` (module and name), from the roots of a
/// link of `objects`: its `exports`, `constructors` and retained data
/// (`live_data`, by object and segment). None if one has none. Links
/// through codegen units, which patches replace, cost more than links
/// through archive members, so chains go through few of them.
pub fn find<'a>(
    objects: &[Object<'a>],
    active: &[bool],
    resolve: &dyn Fn(Ref) -> Ref,
    (exports, constructors): (&BTreeMap<String, Ref>, &[(u32, Ref)]),
    live_data: &dyn Fn(usize, usize) -> bool,
    imports: &mut dyn Iterator<Item = (&str, &str)>,
) -> Option<Vec<Witness>> {
    let mut search = Search { objects, reached: Reached::new(objects), queue: VecDeque::new() };
    for (name, &r) in exports {
        let (object, s) = (&objects[r.0], &objects[r.0].symbols[r.1]);
        if s.undefined() {
            continue;
        }
        let named = s.kind == 0 && object.export_name(s.index) == Some(name.as_str());
        let own = s.flags & 0x20 != 0 || named || object.exports.iter().any(|(export, _)| export == name);
        search.reach(r, 0, false, From::Root(if own { Root::Export } else { Root::Option }));
    }
    for &(_, r) in constructors.iter().filter(|(_, r)| !objects[r.0].lazy) {
        search.reach(r, 0, false, From::Root(Root::Constructor));
    }
    for (oi, object) in objects.iter().enumerate().filter(|&(oi, o)| active[oi] && !o.lazy) {
        for si in retained(object, oi, live_data) {
            search.reach((oi, si), 0, false, From::Root(Root::Retained));
        }
    }
    // Each member reached, by the symbol it was first reached at.
    let mut promoted = HashMap::new();
    let mut found: HashMap<(&str, &str), Ref> = HashMap::new();
    // For each symbol, the first few codegen units' symbols that refer to
    // it: other ways into it should an edit drop one.
    let mut entries: HashMap<Ref, Vec<(Ref, usize)>> = HashMap::new();
    while let Some((cost, r)) = search.queue.pop_front() {
        if search.reached.cost(&r) < cost {
            continue;
        }
        let object = &objects[r.0];
        let s = &object.symbols[r.1];
        if s.undefined() {
            if let Some(import) = object.imports.get(s.index as usize).filter(|_| s.kind == 0) {
                found.entry((import.module, import.name)).or_insert(r);
            }
            continue;
        }
        if object.discarded(s) || s.common() || s.absolute() {
            continue;
        }
        if object.lazy && promoted.insert(r.0, r).is_none() {
            for (si, _) in search.member_roots(r.0, live_data) {
                search.reach(resolve((r.0, si)), cost, true, From::Ref(r, usize::MAX));
            }
        }
        let Some(chunk) = chunk(object, r.1) else { continue };
        let free = object.name.ends_with(')');
        for reloc in object.relocs(chunk).iter().filter(|reloc| reloc.kind != 9) {
            let Some(target) = reloc.symbol_index() else { continue };
            let (target, to) = (target.0 as usize, resolve((r.0, target.0 as usize)));
            if !free {
                let into = entries.entry(to).or_default();
                if into.len() < WAYS && !into.iter().any(|&(from, _)| from == r) {
                    into.push((r, target));
                }
            }
            search.reach(to, cost + u32::from(!free), free, From::Ref(r, target));
        }
    }
    let mut witnesses = Vec::new();
    for (module, field) in imports {
        let target = Target::Import { module: module.to_owned(), name: field.to_owned() };
        for (root, mut nodes) in ways(objects, &search.reached, &entries, *found.get(&(module, field))?)? {
            let import = nodes.pop()?.1.via;
            let nodes = nodes.into_iter().map(|(_, node)| node).collect();
            witnesses.push(Witness { target: target.clone(), root, nodes, import });
        }
    }
    // A member whose constructors or retained data the link keeps must
    // keep a live definition; one with other effects on the link need
    // only stay selected, which a live definition also proves.
    let kept = constructors.iter().map(|&(_, r)| r.0).filter(|&oi| objects[oi].lazy);
    let kept: HashSet<usize> = kept
        .chain(
            (0..objects.len())
                .filter(|&oi| active[oi] && objects[oi].lazy && retained(&objects[oi], oi, live_data).next().is_some()),
        )
        .collect();
    if kept.iter().any(|oi| !promoted.contains_key(oi)) {
        return None;
    }
    let mut members: Vec<(usize, Ref)> =
        promoted.into_iter().filter(|(oi, _)| kept.contains(oi) || effects(&objects[*oi])).collect();
    members.sort_unstable();
    for (oi, at) in members {
        let target = Target::Member(bald_input_name::stable_input_name(&objects[oi].name).into_owned());
        for (root, nodes) in ways(objects, &search.reached, &entries, at)? {
            let nodes = nodes.into_iter().map(|(_, node)| node).collect();
            witnesses.push(Witness { target: target.clone(), root, nodes, import: String::new() });
        }
    }
    Some(witnesses)
}

/// The chain to `end`, and others: a patch replaces codegen units, so
/// where a unit's symbol leads on, another unit's symbol referring to the
/// next may take its place. Those nearest `end` go first.
fn ways(
    objects: &[Object<'_>],
    reached: &Reached,
    entries: &HashMap<Ref, Vec<(Ref, usize)>>,
    end: Ref,
) -> Option<Vec<Way>> {
    let (root, path) = chain(objects, reached, end)?;
    let mut ways = vec![(root, path.clone())];
    let unit = |r: Ref| !objects[r.0].name.ends_with(')');
    for at in (1..path.len()).rev().filter(|&at| unit(path[at - 1].0)) {
        let (target, before) = (path[at].0, path[at - 1].0);
        for &(from, referring) in entries.get(&target).into_iter().flatten().filter(|&&(from, _)| from != before) {
            if ways.len() > WAYS {
                break;
            }
            let Some((root, mut way)) = chain(objects, reached, from) else { continue };
            let mut rest = path[at..].to_vec();
            rest[0].1.via = name(objects, from, referring);
            way.extend(rest);
            ways.push((root, way));
        }
    }
    Some(ways)
}

/// Whether a member affects the link beyond its definitions while it is
/// selected: it exports something itself or contributes custom sections.
fn effects(object: &Object<'_>) -> bool {
    !object.exports.is_empty()
        || object.symbols.iter().any(|s| !s.undefined() && s.flags & 0xa0 != 0)
        || object.custom.iter().any(|c| {
            !c.name.starts_with(".debug_")
                && !c.name.starts_with("reloc.")
                && !matches!(c.name.as_str(), "linking" | "name" | "producers" | "target_features")
        })
}

/// The name symbol `si` of `r`'s object has.
fn name(objects: &[Object<'_>], r: Ref, si: usize) -> String {
    objects[r.0].symbols.get(si).map_or("", |s| s.name).to_owned()
}

/// The chain of `reached` symbols from a root to `end`, each with its node.
fn chain(objects: &[Object<'_>], reached: &Reached, end: Ref) -> Option<Way> {
    let (mut at, mut nodes) = (end, Vec::new());
    loop {
        let (_, from) = reached.get(&at)?;
        let s = &objects[at.0].symbols[at.1];
        let unit = bald_input_name::stable_input_name(&objects[at.0].name).into_owned();
        let via = match from {
            From::Ref(before, referring) => name(objects, before, referring),
            From::Root(_) => String::new(),
        };
        nodes.push((at, Node { unit, name: s.name.to_owned(), local: s.local(), via }));
        match from {
            From::Root(root) => {
                nodes.reverse();
                return Some((root, nodes));
            }
            From::Ref(before, _) if nodes.len() <= reached.len() => at = before,
            From::Ref(..) => return None,
        }
    }
}

/// Whether `object`'s symbol `si` is still the root `root` says.
fn root_holds(root: Root, object: &Object<'_>, si: usize) -> bool {
    let s = &object.symbols[si];
    match root {
        Root::Option => true,
        Root::Export => {
            let named = || object.export_name(s.index).is_some() || object.exports.iter().any(|&(_, f)| f == s.index);
            s.flags & 0x20 != 0 || (s.kind == 0 && named())
        }
        Root::Constructor => object.constructors.iter().any(|&(_, c)| c == si),
        Root::Retained => s.kind == 1 && object.data.get(s.index as usize).is_some_and(|d| d.retain),
    }
}

/// Those of `witnesses` that still hold, with each node in a `replaced`
/// unit found in `inputs`, which replace those units; or why an import has
/// none left: in each, a node is gone, no longer refers to the next, or
/// the root is no longer one.
pub fn hold(witnesses: &[Witness], replaced: &HashSet<&str>, inputs: &[&Object<'_>]) -> Result<Vec<Witness>, String> {
    if !witnesses.iter().any(|w| w.nodes.iter().any(|n| replaced.contains(n.unit.as_str()))) {
        return Ok(witnesses.to_vec());
    }
    let mut defined: HashMap<&str, Vec<Ref>> = HashMap::new();
    for (i, object) in inputs.iter().enumerate() {
        for (si, s) in object.symbols.iter().enumerate() {
            if s.kind <= 1 && !s.undefined() && !s.name.is_empty() {
                defined.entry(s.name).or_default().push((i, si));
            }
        }
    }
    let units: Vec<_> = inputs.iter().map(|o| bald_input_name::stable_input_name(&o.name)).collect();
    let still = |w: &Witness| -> Option<Witness> {
        let mut w = w.clone();
        for i in 0..w.nodes.len() {
            let node = &w.nodes[i];
            if !replaced.contains(node.unit.as_str()) {
                continue;
            }
            let mut matches = defined.get(node.name.as_str()).into_iter().flatten().filter(|&&(o, si)| {
                inputs[o].symbols[si].local() == node.local && (!node.local || units[o] == node.unit)
            });
            let (Some(&(o, si)), None) = (matches.next(), matches.next()) else { return None };
            let object = inputs[o];
            let after = w.nodes.get(i + 1);
            let next = after.map_or(&w.import, |n| &n.via);
            // The reference must still bind as it did: a strong undefined
            // reference, or the next node's own definition in this unit.
            // A weak reference selects no member and binds no import, and
            // a definition of the name here, or (for the import) anywhere,
            // now takes the reference.
            let global =
                |name: &str| defined.get(name).into_iter().flatten().any(|&(o, si)| !inputs[o].symbols[si].local());
            let binds = |t: &Symbol<'_>| match after {
                _ if t.name != next.as_str() => false,
                _ if t.undefined() => !t.weak() && after.map_or(!global(t.name), |n| !n.local),
                // The next node's own lookup then finds this definition.
                Some(n) => {
                    t.local() == n.local && replaced.contains(n.unit.as_str()) && (!n.local || n.unit == node.unit)
                }
                None => false,
            };
            let refers = |chunk: &Chunk<'_>| {
                let mut targets = object.relocs(chunk).iter().filter_map(|r| r.symbol_index());
                targets.any(|t| object.symbols.get(t.0 as usize).is_some_and(binds))
            };
            if i == 0 && !root_holds(w.root, object, si) {
                return None;
            }
            // A replaced member's own definition ends its chain.
            let own = matches!(&w.target, Target::Member(unit) if after.is_none() && *unit == units[o]);
            if !own && (next.is_empty() || !chunk(object, si).is_some_and(refers)) {
                return None;
            }
            w.nodes[i].unit = units[o].clone().into_owned();
        }
        Some(w)
    };
    let held: Vec<Witness> = witnesses.iter().filter_map(still).collect();
    let kept: HashSet<&Target> = held.iter().map(|w| &w.target).collect();
    if let Some(w) = witnesses.iter().find(|w| !kept.contains(&w.target)) {
        return Err(match &w.target {
            Target::Import { module, name } => format!("the edit may drop the import {module}.{name}"),
            Target::Member(unit) => format!("the edit may leave {unit} out, or its constructors"),
        });
    }
    drop(kept);
    Ok(held)
}

/// The members `witnesses` keep.
pub fn members(witnesses: &[Witness]) -> HashSet<&str> {
    (witnesses.iter())
        .filter_map(|w| match &w.target {
            Target::Member(unit) => Some(unit.as_str()),
            Target::Import { .. } => None,
        })
        .collect()
}
