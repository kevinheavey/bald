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
use std::cell::Cell;
use std::collections::{BTreeMap, VecDeque};

type Ref = (usize, usize);

/// A chain from its root, each symbol with its node.
type Way = (Root, Vec<(Ref, Node)>);

/// Other ways to each import a witness set keeps, at most, and other
/// referrers it notes of each symbol.
const WAYS: usize = 8;

/// Nodes that all of a link's witnesses may have. Each witness repeats its
/// whole chain, so many targets at the end of long chains could take more
/// memory than the link has. Such a link records none.
const NODES: usize = 1 << 20;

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
    banned: &'s HashSet<Ref>,
}

impl Search<'_, '_> {
    /// Reach `r` at `cost`, by way of `from`, if that is cheaper than so
    /// far: a link of no cost goes first (a 0-1 breadth-first search).
    fn reach(&mut self, r: Ref, cost: u32, free: bool, from: From) {
        if self.reached.cost(&r) <= cost || self.banned.contains(&r) {
            return;
        }
        self.reached.insert(r, (cost, from));
        match free {
            true => self.queue.push_front((cost, r)),
            false => self.queue.push_back((cost, r)),
        }
    }

    /// A member's constructors and what it retains, live once it is.
    fn member_roots(
        &self,
        oi: usize,
        resolve: &dyn Fn(Ref) -> Ref,
        live_data: &dyn Fn(usize, usize) -> bool,
    ) -> Vec<(usize, Root)> {
        let object = &self.objects[oi];
        let constructors = object.constructors.iter().map(|&(_, si)| (si, Root::Constructor));
        constructors.chain(retained(object, oi, resolve, live_data).map(|si| (si, Root::Retained))).collect()
    }
}

/// The symbols that name `object`'s retained live data, and the functions
/// and data marked `used`, of those that prevail.
fn retained<'o>(
    object: &'o Object<'_>,
    oi: usize,
    resolve: &'o dyn Fn(Ref) -> Ref,
    live: &'o dyn Fn(usize, usize) -> bool,
) -> impl Iterator<Item = usize> {
    (object.symbols.iter().enumerate())
        .filter(|(_, s)| !s.undefined() && !s.name.is_empty())
        .filter(move |&(si, s)| {
            let used = || no_strip(s) && !object.discarded(s) && (s.local() || resolve((oi, si)) == (oi, si));
            let di = s.index as usize;
            match s.kind {
                0 => used(),
                1 => object.data.get(di).is_some_and(|d| !d.discarded && (d.retain || used())) && live(oi, di),
                _ => false,
            }
        })
        .map(|(si, _)| si)
}

/// WASM_SYM_NO_STRIP: `used`.
fn no_strip(s: &Symbol<'_>) -> bool {
    s.flags & 0x80 != 0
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

/// What one search from the link's roots found.
struct Explored<'s, 'a> {
    search: Search<'s, 'a>,
    /// Each member reached, by the symbol it was first reached at.
    promoted: HashMap<usize, Ref>,
    found: HashMap<(&'a str, &'a str), Ref>,
    /// For each symbol, the first few codegen units' symbols that refer to
    /// it: other ways into it should an edit drop one.
    entries: HashMap<Ref, Vec<(Ref, usize)>>,
}

/// The link's roots.
type Roots<'r> = (&'r BTreeMap<String, Ref>, &'r [(u32, Ref)]);

/// Search from the roots of a link of `objects`, reaching none of `banned`.
fn explore<'s, 'a>(
    objects: &'s [Object<'a>],
    (active, resolve): (&[bool], &dyn Fn(Ref) -> Ref),
    (exports, constructors): Roots<'_>,
    live_data: &dyn Fn(usize, usize) -> bool,
    banned: &'s HashSet<Ref>,
) -> Explored<'s, 'a> {
    let mut search = Search { objects, reached: Reached::new(objects), queue: VecDeque::new(), banned };
    let mut named: HashMap<usize, HashSet<&str>> = HashMap::new();
    for (name, &r) in exports {
        let (object, s) = (&objects[r.0], &objects[r.0].symbols[r.1]);
        if s.undefined() {
            continue;
        }
        let own = s.flags & 0x20 != 0
            || s.kind == 0 && object.export_name(s.index) == Some(name.as_str())
            || !object.exports.is_empty()
                && (named.entry(r.0))
                    .or_insert_with(|| object.exports.iter().map(|(export, _)| export.as_str()).collect())
                    .contains(name.as_str());
        search.reach(r, 0, false, From::Root(if own { Root::Export } else { Root::Option }));
    }
    for &(_, r) in constructors.iter().filter(|(_, r)| !objects[r.0].lazy) {
        search.reach(r, 0, false, From::Root(Root::Constructor));
    }
    for (oi, object) in objects.iter().enumerate().filter(|&(oi, o)| active[oi] && !o.lazy) {
        for si in retained(object, oi, resolve, live_data) {
            search.reach((oi, si), 0, false, From::Root(Root::Retained));
        }
    }
    let mut promoted = HashMap::new();
    let mut found: HashMap<(&'a str, &'a str), Ref> = HashMap::new();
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
            for (si, _) in search.member_roots(r.0, resolve, live_data) {
                search.reach(resolve((r.0, si)), cost, true, From::Ref(r, usize::MAX));
            }
        }
        let Some(chunk) = chunk(object, r.1) else { continue };
        let free = object.name.ends_with(')');
        for reloc in object.relocs(chunk).iter().filter(|reloc| reloc.kind != 9) {
            let Some(target) = reloc.symbol_index() else { continue };
            let (target, to) = (target.0 as usize, resolve((r.0, target.0 as usize)));
            // Its target can be there only for as long as another reference
            // asks for it: a weak one selects no member and imports nothing.
            let weak = object.symbols[target].undefined() && object.symbols[target].weak();
            if weak && (objects[to.0].lazy || objects[to.0].symbols[to.1].undefined()) {
                continue;
            }
            if !free {
                let into = entries.entry(to).or_default();
                if into.len() < WAYS && !into.iter().any(|&(from, _)| from == r) {
                    into.push((r, target));
                }
            }
            search.reach(to, cost + u32::from(!free), free, From::Ref(r, target));
        }
    }
    Explored { search, promoted, found, entries }
}

/// Rounds of searches for other ways to each target, each reaching none of
/// the symbols the ways found so far enter from a codegen unit's
/// reference out of it: an edit that drops one such reference may keep
/// another.
const ROUNDS: usize = 4;

/// What several inputs have parts of, in the inputs' order.
#[derive(PartialEq, Eq, Hash)]
enum Shared {
    Priority(u32),
    Bounds,
    Custom,
}

/// The archive members whose place among the link's `active` inputs shows
/// in its image: another input has constructors of the same priority, data
/// in the same section with `__start_` and `__stop_` symbols, or a part of
/// the same custom section.
pub fn ordered(objects: &[Object<'_>], active: &[bool]) -> Vec<String> {
    let mut sharing: HashMap<(Shared, &str), Vec<usize>> = HashMap::new();
    for (oi, object) in objects.iter().enumerate().filter(|&(oi, _)| active[oi]) {
        let constructors = object.constructors.iter().map(|&(priority, _)| (Shared::Priority(priority), ""));
        let bounded = object.data_names.iter().filter(|name| bald_wasm_replace_facts::bounded(name));
        let bounded = bounded.map(|&name| (Shared::Bounds, name));
        let customs = bald_wasm_replace_facts::customs(object).map(|c| (Shared::Custom, c.name.as_str()));
        for key in constructors.chain(bounded).chain(customs) {
            let inputs = sharing.entry(key).or_default();
            if inputs.last() != Some(&oi) {
                inputs.push(oi);
            }
        }
    }
    let shared = sharing.into_values().filter(|inputs| inputs.len() > 1).flatten();
    let mut members: Vec<usize> = shared.filter(|&oi| objects[oi].name.ends_with(')')).collect();
    members.sort_unstable();
    members.dedup();
    members.into_iter().map(|oi| bald_input_name::stable_input_name(&objects[oi].name).into_owned()).collect()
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
    roots: Roots<'_>,
    live_data: &dyn Fn(usize, usize) -> bool,
    imports: &mut dyn Iterator<Item = (&str, &str)>,
) -> Option<Vec<Witness>> {
    let left = Cell::new(NODES);
    let none = HashSet::new();
    let Explored { search, promoted, found, entries } = explore(objects, (active, resolve), roots, live_data, &none);
    let constructors = roots.1;
    let imports: Vec<(&str, &str)> = imports.collect();
    // A member that is not live runs a constructor it lists only while something
    // else keeps the function, another input's copy. No witness says whether
    // an edit changes that.
    if (objects.iter().enumerate())
        .filter(|(oi, object)| active[*oi] && object.lazy && !promoted.contains_key(oi))
        .any(|(oi, object)| object.constructors.iter().any(|&(_, si)| shares(object, (oi, si), resolve)))
    {
        return None;
    }
    // A member that lists constructors, though another input's copies of them
    // may prevail, or whose retained data the link keeps, must
    // keep a live definition; one with other effects on the link need
    // only stay selected, which a live definition also proves.
    let kept = constructors.iter().map(|&(_, r)| r.0).filter(|&oi| objects[oi].lazy);
    let kept: HashSet<usize> = kept
        .chain((0..objects.len()).filter(|&oi| {
            let data = |s: &Symbol<'_>| s.kind == 1 && (objects[oi].data[s.index as usize].retain || s.local());
            let mut retained = retained(&objects[oi], oi, resolve, live_data);
            active[oi] && objects[oi].lazy && retained.any(|si| data(&objects[oi].symbols[si]))
        }))
        .chain(promoted.keys().copied().filter(|&oi| !objects[oi].constructors.is_empty()))
        .collect();
    if kept.iter().any(|oi| !promoted.contains_key(oi)) {
        return None;
    }
    let mut members: Vec<usize> =
        promoted.keys().copied().filter(|oi| kept.contains(oi) || effects(&objects[*oi])).collect();
    members.sort_unstable();
    // Each target, and where a search reached it.
    let targets = |found: &HashMap<(&str, &str), Ref>, promoted: &HashMap<usize, Ref>| {
        let imports = imports.iter().map(|&(module, field)| {
            let target = Target::Import { module: module.to_owned(), name: field.to_owned() };
            (target, found.get(&(module, field)).copied())
        });
        let members = members.iter().map(|&oi| {
            (
                Target::Member(bald_input_name::stable_input_name(&objects[oi].name).into_owned()),
                promoted.get(&oi).copied(),
            )
        });
        imports.chain(members).collect::<Vec<_>>()
    };
    let mut witnesses: Vec<Witness> = Vec::new();
    // The witnesses of each target, which `targets` lists in one order.
    let mut known: Vec<Vec<usize>> = vec![Vec::new(); imports.len() + members.len()];
    let mut fresh = Vec::new();
    // Keep each way: an import's last node is the reference to it.
    let mut keep = |at: usize, target: &Target, (root, mut nodes): Way, fresh: &mut Vec<Vec<Ref>>| {
        let refs = nodes.iter().map(|&(r, _)| r).collect();
        let import = match target {
            Target::Import { .. } => nodes.pop()?.1.via,
            Target::Member(_) => String::new(),
        };
        let nodes = nodes.into_iter().map(|(_, node)| node).collect();
        let witness = Witness { target: target.clone(), root, nodes, import, broken: Vec::new() };
        if !known[at].iter().any(|&i| witnesses[i] == witness) {
            known[at].push(witnesses.len());
            witnesses.push(witness);
            fresh.push(refs);
        }
        Some(())
    };
    for (at, (target, end)) in targets(&found, &promoted).into_iter().enumerate() {
        for way in ways(objects, &search.reached, &entries, end?, &left)? {
            keep(at, &target, way, &mut fresh)?;
        }
    }
    let unit = |r: &Ref| !objects[r.0].name.ends_with(')');
    let mut banned = HashSet::new();
    for _ in 0..ROUNDS {
        let before = banned.len();
        for path in std::mem::take(&mut fresh) {
            // A reference out of a unit: one inside it leads on to the next.
            let out = |pair: &&[Ref]| unit(&pair[0]) && pair[0].0 != pair[1].0;
            banned.extend(path.windows(2).filter(out).map(|pair| pair[1]));
        }
        if banned.len() == before {
            break;
        }
        let other = explore(objects, (active, resolve), roots, live_data, &banned);
        for (at, (target, end)) in targets(&other.found, &other.promoted).into_iter().enumerate() {
            if let Some(way) = end.and_then(|end| chain(objects, &other.search.reached, end, &left)) {
                keep(at, &target, way, &mut fresh)?;
            }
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
    left: &Cell<usize>,
) -> Option<Vec<Way>> {
    let (root, path) = chain(objects, reached, end, left)?;
    let mut ways = vec![(root, path.clone())];
    let unit = |r: Ref| !objects[r.0].name.ends_with(')');
    for at in (1..path.len()).rev().filter(|&at| unit(path[at - 1].0)) {
        let (target, before) = (path[at].0, path[at - 1].0);
        for &(from, referring) in entries.get(&target).into_iter().flatten().filter(|&&(from, _)| from != before) {
            if ways.len() > WAYS {
                break;
            }
            let Some((root, mut way)) = chain(objects, reached, from, left) else { continue };
            let Some(rest) = left.get().checked_sub(path.len() - at) else { break };
            left.set(rest);
            let mut rest = path[at..].to_vec();
            rest[0].1.via = name(objects, from, referring);
            way.extend(rest);
            ways.push((root, way));
        }
    }
    Some(ways)
}

/// Whether the constructor that `object` lists as its symbol `r` can run as
/// another input's copy.
fn shares(object: &Object<'_>, r: Ref, resolve: &dyn Fn(Ref) -> Ref) -> bool {
    let s = &object.symbols[r.1];
    !s.local() && (s.undefined() || object.discarded(s) || resolve(r) != r)
}

/// Whether a member affects the link beyond its definitions while it is
/// selected: it exports something itself or contributes custom sections.
fn effects(object: &Object<'_>) -> bool {
    !object.exports.is_empty()
        || object.symbols.iter().any(|s| !s.undefined() && s.flags & 0xa0 != 0)
        || bald_wasm_replace_facts::customs(object).next().is_some()
}

/// The name symbol `si` of `r`'s object has.
fn name(objects: &[Object<'_>], r: Ref, si: usize) -> String {
    objects[r.0].symbols.get(si).map_or("", |s| s.name).to_owned()
}

/// The chain of `reached` symbols from a root to `end`, each with its node.
/// None if it needs more than the `left` nodes.
fn chain(objects: &[Object<'_>], reached: &Reached, end: Ref, left: &Cell<usize>) -> Option<Way> {
    let (mut at, mut nodes) = (end, Vec::new());
    loop {
        let (_, from) = reached.get(&at)?;
        left.set(left.get().checked_sub(1)?);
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

/// Whether `object`'s symbol `si` is still the root `root` says, where
/// `constructor` says whether it is one.
fn root_holds(root: Root, object: &Object<'_>, si: usize, constructor: impl FnOnce() -> bool) -> bool {
    let s = &object.symbols[si];
    match root {
        Root::Option => true,
        Root::Export => s.flags & 0x20 != 0 || (s.kind == 0 && object.export_name(s.index).is_some()),
        Root::Constructor => constructor(),
        Root::Retained if s.kind <= 1 && no_strip(s) => true,
        Root::Retained => s.kind == 1 && object.data.get(s.index as usize).is_some_and(|d| d.retain),
    }
}

/// `witnesses` with each node in a `replaced` unit found in `inputs`,
/// which replace those units, and the units in which each is broken: a
/// node is gone, no longer refers to the next, or the root is no longer
/// one. A broken witness is kept, as an edit undone may mend it; or why a
/// target has none that holds.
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
    // Many witnesses may pass through one long function or segment: after a
    // few, the symbols it refers to are looked up by name.
    let mut referring: HashMap<Ref, (usize, HashMap<&str, Vec<usize>>)> = HashMap::new();
    let mut constructors: HashMap<usize, HashSet<usize>> = HashMap::new();
    let still = |w: &Witness| -> Witness {
        let mut w = w.clone();
        w.broken.retain(|unit| !replaced.contains(unit.as_str()));
        for i in 0..w.nodes.len() {
            let node = &w.nodes[i];
            if !replaced.contains(node.unit.as_str()) {
                continue;
            }
            let mut matches = defined.get(node.name.as_str()).into_iter().flatten().filter(|&&(o, si)| {
                inputs[o].symbols[si].local() == node.local && (!node.local || units[o] == node.unit)
            });
            let (Some(&(o, si)), None) = (matches.next(), matches.next()) else {
                breaks(&mut w, i);
                continue;
            };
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
                let relocs = object.relocs(chunk).iter();
                let long = relocs.len() > 64;
                let mut targets = relocs.filter_map(|r| r.symbol_index()).map(|t| t.0 as usize);
                let few = !long || {
                    let (asked, named) = referring.entry((o, si)).or_default();
                    *asked += 1;
                    if *asked == 16 {
                        for t in targets.by_ref().collect::<HashSet<_>>() {
                            if let Some(s) = object.symbols.get(t) {
                                named.entry(s.name).or_default().push(t);
                            }
                        }
                    }
                    *asked < 16
                };
                if few {
                    return targets.any(|t| object.symbols.get(t).is_some_and(binds));
                }
                let named = referring[&(o, si)].1.get(next.as_str());
                named.into_iter().flatten().any(|&t| binds(&object.symbols[t]))
            };
            // A replaced member's own definition ends its chain.
            let own = matches!(&w.target, Target::Member(unit) if after.is_none() && *unit == units[o]);
            let constructor = || {
                (constructors.entry(o))
                    .or_insert_with(|| object.constructors.iter().map(|&(_, si)| si).collect())
                    .contains(&si)
            };
            if (i == 0 && !root_holds(w.root, object, si, constructor))
                || (!own && (next.is_empty() || !chunk(object, si).is_some_and(refers)))
            {
                breaks(&mut w, i);
                continue;
            }
            w.nodes[i].unit = units[o].clone().into_owned();
        }
        w
    };
    let held: Vec<Witness> = witnesses.iter().map(still).collect();
    let kept: HashSet<&Target> = held.iter().filter(|w| w.broken.is_empty()).map(|w| &w.target).collect();
    if let Some(w) = witnesses.iter().find(|w| !kept.contains(&w.target)) {
        return Err(match &w.target {
            Target::Import { module, name } => format!("the edit may drop the import {module}.{name}"),
            Target::Member(unit) => format!("the edit may leave {unit} out, or its constructors"),
        });
    }
    drop(kept);
    Ok(held)
}

/// Note that `w` is broken in the unit of its node `i`.
fn breaks(w: &mut Witness, i: usize) {
    if !w.broken.contains(&w.nodes[i].unit) {
        w.broken.push(w.nodes[i].unit.clone());
    }
}

/// The members `witnesses` that hold keep.
pub fn members(witnesses: &[Witness]) -> HashSet<&str> {
    (witnesses.iter().filter(|w| w.broken.is_empty()))
        .filter_map(|w| match &w.target {
            Target::Member(unit) => Some(unit.as_str()),
            Target::Import { .. } => None,
        })
        .collect()
}
