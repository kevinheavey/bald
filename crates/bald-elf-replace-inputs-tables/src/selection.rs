//! Which archive members a full link of the relink's objects would select.

use crate::{Tables, name_hash};
use bald_elf_replace::Changed;
use bald_elf_replace_old::stable;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL, STB_WEAK};
use rustc_hash::{FxHashMap, FxHashSet};

/// The indices into `tables` of the archive members a full link would
/// select now: those defining a name the objects (as they are now) leave
/// undefined, and what those leave undefined in turn. `settled` are the names
/// (by hash) the shared libraries ahead of the archives define, which select
/// nothing: the tables hold no library.
///
/// A name that two members of the link define selects neither here. Which one it
/// selects depends on what the link loads first, which this does not follow.
pub fn selected<const PROVIDER_ONLY: bool>(
    par: &bald_par::Par,
    tables: &Tables<'_>,
    changed: &[Changed<'_>],
    mut settled: FxHashSet<u64>,
) -> Result<FxHashSet<usize>, String> {
    let lookup = tables.lookup(par);
    if !lookup.unreadable().is_empty() {
        return Err("an archive symbol table is unreadable".into());
    }
    let names = lookup.globals().iter().map(Vec::len).sum(); // sized once: a million names grew it twenty times
    settled.reserve(names);
    let (mut owner, mut ambiguous): (FxHashMap<u64, usize>, FxHashSet<u64>) = Default::default();
    owner.reserve(names);
    let mut wanted: Vec<u64> = Vec::new();
    for (k, table) in tables.tables.iter().enumerate() {
        if table.member.name.is_some() {
            let loaded = table.member.recorded.is_some();
            for global in lookup.globals()[k].iter().filter(|global| loaded && global.defined) {
                if *owner.entry(global.hash).or_insert(k) != k {
                    ambiguous.insert(global.hash);
                }
            }
            continue;
        }
        let shared = table.member.data.get(16) == Some(&3);
        for global in &lookup.globals()[k] {
            if global.defined {
                settled.insert(global.hash);
            } else if !global.weak && !shared && table.member.recorded.is_some() {
                wanted.push(global.hash);
            }
        }
    }
    // The changed objects that are no archive's members are in no table.
    for c in changed.iter().filter(|c| !c.key.ends_with(')')) {
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            if symbol.binding() == STB_LOCAL {
                continue;
            }
            let hash = name_hash(c.object.symbol_name(i));
            if symbol.shndx != u32::from(SHN_UNDEF) {
                settled.insert(hash);
            } else if symbol.binding() != STB_WEAK {
                wanted.push(hash);
            }
        }
    }
    // A hash two names share can only make a member look unneeded: a full link.
    let provider = |hash| {
        if PROVIDER_ONLY { lookup.provider(hash) } else { lookup.indexed_provider(par, hash) }
    };
    let mut selected = FxHashSet::default();
    while let Some(hash) = wanted.pop() {
        if settled.contains(&hash) || ambiguous.contains(&hash) {
            continue;
        }
        // The first member that defines it, in the tables' order.
        let Some(k) = provider(hash) else {
            // The fixed index cannot acquire a provider later in this walk.
            settled.insert(hash);
            continue;
        };
        if !selected.insert(k) {
            continue;
        }
        for global in &lookup.globals()[k] {
            if global.defined {
                settled.insert(global.hash);
            } else if !global.weak {
                wanted.push(global.hash);
            }
        }
    }
    Ok(selected)
}

/// The indices into `tables` of the members that GNU ld loads in any case, whatever it loads first: an object ahead of the
/// archive, or a member that it loads in any case of this or an earlier archive, asks strongly for a name that no object
/// or library (`settled`) ahead defines, and no other member of this or an earlier archive. GNU ld looks through an
/// archive until it loads nothing more. `place` says where the command line has an object or an archive.
pub fn certain(
    par: &bald_par::Par,
    tables: &Tables<'_>,
    changed: &[Changed<'_>],
    settled: &FxHashSet<u64>,
    place: &dyn Fn(&str) -> Option<usize>,
) -> FxHashSet<usize> {
    let globals = tables.lookup(par).globals();
    let places: Vec<Option<usize>> = tables.tables.iter().map(|table| place(&table.member.path)).collect();
    let member = |k: usize| tables.tables[k].member.name.is_some();
    // Only a name that a member defines matters, and most have no definition there.
    let of_members = globals.iter().enumerate().filter(|&(k, _)| member(k)).flat_map(|(_, globals)| globals);
    let offered: FxHashSet<u64> = of_members.filter(|global| global.defined).map(|global| global.hash).collect();
    // What asks, with a rank: that of an archive is at least the rank of its own members, and of all objects ahead.
    let (ahead, within) = (|at: usize| 2 * at + 1, |at: usize| 2 * at);
    let mut asked: Vec<(u64, usize)> = Vec::new();
    let edited: FxHashSet<String> = changed.iter().map(|c| stable(&c.key)).collect();
    let objects = places.iter().enumerate().filter(|&(k, _)| !member(k) && tables.tables[k].member.recorded.is_some());
    for (k, at) in objects.filter(|&(k, _)| !edited.contains(&stable(&tables.tables[k].member.path))) {
        let strong =
            globals[k].iter().filter(|global| !global.defined && !global.weak && offered.contains(&global.hash));
        asked.extend(at.iter().flat_map(|&at| strong.clone().map(move |global| (global.hash, ahead(at)))));
    }
    // The changed objects that are no archive's members are in no table.
    let mut defined: FxHashMap<u64, Option<usize>> = FxHashMap::default();
    for c in changed.iter().filter(|c| !c.key.ends_with(')')) {
        let at = place(&c.key);
        for (i, symbol) in c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.binding() != STB_LOCAL) {
            let hash = name_hash(c.object.symbol_name(i));
            if symbol.shndx != u32::from(SHN_UNDEF) {
                defined.entry(hash).and_modify(|first| *first = (*first).min(at)).or_insert(at);
            } else if symbol.binding() != STB_WEAK {
                asked.extend(at.map(|at| (hash, ahead(at))));
            }
        }
    }
    let (mut certain, mut done): (FxHashSet<usize>, FxHashMap<u64, usize>) = Default::default();
    while let Some((hash, rank)) = asked.pop() {
        if !offered.contains(&hash) || settled.contains(&hash) || done.get(&hash).is_some_and(|&least| least <= rank) {
            continue;
        }
        done.insert(hash, rank);
        // The first archive that has it, if the object is ahead of that.
        let definers: Vec<usize> = tables.named(par, hash).filter(|(_, g)| g.defined).map(|(k, _)| k).collect();
        let of_members = definers.iter().copied().filter(|&k| member(k));
        let Some((at, k)) = of_members.clone().map(|k| (places[k], k)).min() else { continue };
        let Some(at) = at.filter(|&at| rank <= within(at)) else { continue };
        let alone = of_members.clone().all(|other| other == k || places[other].is_some_and(|there| there > at));
        let met = |there: Option<usize>| there.is_none_or(|there| there < at);
        let kept = |k: usize| !member(k) && !edited.contains(&stable(&tables.tables[k].member.path));
        let object =
            definers.iter().any(|&k| kept(k) && met(places[k])) || defined.get(&hash).is_some_and(|&there| met(there));
        if alone && !object && certain.insert(k) {
            let strong = globals[k].iter().filter(|global| !global.defined && !global.weak);
            asked.extend(strong.map(|global| (global.hash, within(at))));
        }
    }
    certain
}
