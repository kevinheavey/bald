//! Whether the archive members that an edit may no longer ask for are surely loaded still.
//!
//! A full proof reads the symbol table of every object of the link. Most often the answer is near: an object ahead of the
//! archive asks for another name of the member, or a member that is surely loaded does. The cache's records say who asks,
//! and the archives' tables who else defines the name.
pub mod next;
pub mod other;

use bald_elf_replace::Changed;
use bald_elf_replace_elf::Elf;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_elf_replace_state::Object;
use bald_elf_types::{ET_DYN, SHN_UNDEF, SHT_DYNSYM, STB_LOCAL, STB_WEAK};
use bald_failure::Failure;
use bald_input_name::name_confirm;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const WEAK: u32 = 1 << 19;
const DEFINED: u32 = 1 << 20 | GsymMeta::REPLACE_FULL_LINK | GsymMeta::PLUGIN_IR_DEFINITION;

/// A member that has to be loaded still.
struct Goal<'a> {
    key: String,
    archive: &'a str,
    at: usize,
    /// Its names in the archive's table, and where the member is there.
    names: Vec<&'a [u8]>,
    header: usize,
    sure: bool,
    /// The members that ask for a name that only this one defines.
    askers: Vec<String>,
}

/// What a linked input asks for strongly, or defines, of some names.
enum Says {
    Asks,
    Defines,
}

/// Whether each member that defined one of the names `risky` (hashes) before the edit, or does now, is surely loaded. A
/// no only means that this does not show it. `changed` are the edited objects, as they are now.
pub fn all(par: &bald_par::Par, shelf: &Shelf<'_, '_, '_>, changed: &[Changed<'_>], risky: &FxHashSet<u64>) -> bool {
    try_all(par, shelf, changed, risky).is_ok()
}

fn try_all(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    risky: &FxHashSet<u64>,
) -> Result<(), Failure> {
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let entries: Vec<_> = shelf.loaded.index.iter().collect();
    let placed: Vec<&Object> = shelf.state.iter().flat_map(|state| &state.objects).collect();
    let mut wanted: FxHashSet<String> = (par.iter(&entries))
        .filter(|(key, _)| key.ends_with(b")"))
        .filter(|(_, entry)| entry.meta().iter().any(|m| m.flags & DEFINED != 0 && risky.contains(&m.c)))
        .filter_map(|(key, _)| std::str::from_utf8(key).ok().map(stable))
        .collect();
    let members = placed.iter().filter(|object| object.key.ends_with(')'));
    let had = members.filter(|object| defined(object).any(|name| risky.contains(&hash(name))));
    wanted.extend(had.map(|object| object.key.clone()));
    for c in changed.iter().filter(|c| c.key.ends_with(')')) {
        if says(c).any(|(name, says)| matches!(says, Says::Defines) && risky.contains(&hash(name))) {
            wanted.insert(c.key.clone());
        }
    }
    let mut goals: Vec<Goal<'_>> = Vec::new();
    let archives = Archives::of(shelf);
    // Each round looks at who asks for the members that the one before found.
    for _ in 0..4 {
        if wanted.is_empty() {
            break;
        }
        let first = goals.len();
        if first + wanted.len() > 32 {
            return Err(Failure::Unproven);
        }
        for key in wanted.drain() {
            goals.push(goal(shelf, &archives, key).ok_or(Failure::Unproven)?);
        }
        let found =
            round(par, shelf, changed, (&entries, &placed, &archives), &goals[first..]).ok_or(Failure::Unproven)?;
        for (goal, (sure, askers)) in goals[first..].iter_mut().zip(found) {
            (goal.sure, goal.askers) = (sure, askers);
        }
        // A member that is surely loaded asks surely.
        loop {
            let sure: FxHashSet<&str> = goals.iter().filter(|goal| goal.sure).map(|goal| goal.key.as_str()).collect();
            let by_member = |goal: &Goal<'_>| goal.askers.iter().any(|key| sure.contains(key.as_str()));
            let more: Vec<usize> = (0..goals.len()).filter(|&i| !goals[i].sure && by_member(&goals[i])).collect();
            if more.is_empty() {
                break;
            }
            more.iter().for_each(|&i| goals[i].sure = true);
        }
        let known: FxHashSet<&str> = goals.iter().map(|goal| goal.key.as_str()).collect();
        let open = goals.iter().filter(|goal| !goal.sure).flat_map(|goal| &goal.askers);
        wanted = open.filter(|key| !known.contains(key.as_str())).cloned().collect();
    }
    goals.iter().all(|goal| goal.sure).then_some(()).ok_or(Failure::Unproven)
}

fn defined(object: &Object) -> impl Iterator<Item = &[u8]> {
    object.names.iter().map(|name| name.name.as_slice()).chain(object.spare.iter().map(Vec::as_slice))
}

fn says<'a>(c: &'a Changed<'_>) -> impl Iterator<Item = (&'a [u8], Says)> {
    let globals = c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.binding() != STB_LOCAL);
    globals.filter_map(|(i, symbol)| {
        let says = match symbol.shndx == u32::from(SHN_UNDEF) {
            true if symbol.binding() == STB_WEAK => return None,
            true => Says::Asks,
            false => Says::Defines,
        };
        Some((c.object.symbol_name(i), says))
    })
}

fn archive_of(key: &str) -> Option<&str> {
    key.strip_suffix(')').and_then(|key| key.split_once('(')).map(|(archive, _)| archive)
}

fn archives<'a>(shelf: &'a Shelf<'_, '_, '_>) -> impl Iterator<Item = &'a str> {
    let archives =
        shelf.loaded.index.iter().filter(|(_, entry)| entry.nsyms == 0 && entry.patch().starts_with(b"BELFAR"));
    archives.filter_map(|(key, _)| std::str::from_utf8(key).ok())
}

/// The link's regular archives, listed once: the cache has a record for each of tens of thousands of members beside them.
struct Archives<'a> {
    /// Each path, and the archive that the stable key of a member of it names.
    paths: Vec<(&'a str, String)>,
    /// Its place in the command line, if that tells one.
    places: FxHashMap<&'a str, Option<usize>>,
}

impl<'a> Archives<'a> {
    fn of(shelf: &'a Shelf<'_, '_, '_>) -> Self {
        let named = |path| archive_of(&stable(&format!("{path}()"))).unwrap_or_default().to_owned();
        let paths: Vec<_> = archives(shelf).map(|path| (path, named(path))).collect();
        let places = paths.iter().map(|&(path, _)| (path, shelf.place(path))).collect();
        Self { paths, places }
    }
}

/// The member with a stable key, if its archive is one whose place the command line tells, and has a table.
fn goal<'a>(shelf: &'a Shelf<'_, '_, '_>, archives: &Archives<'a>, key: String) -> Option<Goal<'a>> {
    let of = archive_of(&key)?;
    let &(archive, _) = archives.paths.iter().find(|(path, named)| *path == of || *named == of)?;
    let data = shelf.others.mapped(shelf.others.now(archive)).1?;
    let members = bald_elf_archive_patch::regular_members(data)?;
    let mut named = members.iter().filter(|(name, _)| stable(&format!("{archive}({name})")) == key);
    let (_, body) = named.next().filter(|_| named.next().is_none())?;
    // (A member's bytes follow its header.)
    let header = (body.as_ptr() as usize).checked_sub(data.as_ptr() as usize + 60)?;
    let names = bald_ar::gnu_symbols(data)?.filter(|&(_, at)| at == header).map(|(name, _)| name).collect();
    Some(Goal { at: archives.places[archive]?, key, archive, names, header, sure: false, askers: Vec::new() })
}

type Entry<'a> = (&'a &'a [u8], &'a bald_input_cache_format::EntryView<'a>);

/// Of each goal, whether an object ahead asks for a name that only it defines, or it before the others, and the members
/// that ask for one that only it does.
fn round(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    (entries, placed, archives): (&[Entry<'_>], &[&Object], &Archives<'_>),
    goals: &[Goal<'_>],
) -> Option<Vec<(bool, Vec<String>)>> {
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let mut of: FxHashMap<u64, Option<usize>> = FxHashMap::default();
    let mut texts: FxHashMap<&[u8], u64> = FxHashMap::default();
    for (k, goal) in goals.iter().enumerate() {
        for name in &goal.names {
            let hash = hash(name);
            texts.insert(name, hash);
            of.entry(hash).and_modify(|goal| *goal = None).or_insert(Some(k));
        }
    }
    let bits = of.keys().fold(0u64, |bits, hash| bits | 1 << (hash % 64));
    let names = |hash: u64| bits >> (hash % 64) & 1 != 0 && of.contains_key(&hash);
    // What the inputs say of these names now: an edited object as it is, one that a patch has laid out as the patch
    // recorded it, and any other as the full link did.
    let mut found: Vec<(String, u64, Says)> = Vec::new();
    // (The records keep a codegen unit that is no input any more.)
    let gone = shelf.others.changes.churn.iter().flat_map(|churn| &churn.removed);
    let gone: Vec<String> = gone.map(|path| stable(path)).collect();
    let mut newer: FxHashSet<&str> = gone.iter().map(String::as_str).collect();
    for c in changed {
        newer.insert(&c.key);
        let said = says(c).map(|(name, says)| (hash(name), says)).filter(|&(hash, _)| names(hash));
        found.extend(said.map(|(hash, says)| (c.key.clone(), hash, says)));
    }
    for object in placed {
        if newer.insert(&object.key) {
            let weak: FxHashSet<&[u8]> = object.weak_undefined.iter().map(Vec::as_slice).collect();
            let asks = object.undefined.iter().map(Vec::as_slice).filter(|name| !weak.contains(name));
            let said = asks.map(|name| (name, Says::Asks)).chain(defined(object).map(|name| (name, Says::Defines)));
            let said = said.map(|(name, says)| (hash(name), says)).filter(|&(hash, _)| names(hash));
            found.extend(said.map(|(hash, says)| (object.key.clone(), hash, says)));
        }
    }
    let recorded: Vec<(String, u64, Says)> = (par.iter(entries))
        .flat_map_iter(|(key, entry)| {
            let said = |m: &GsymMeta| match m.flags {
                flags if flags & DEFINED != 0 => Some(Says::Defines),
                flags if flags & (WEAK | GsymMeta::GROUPED_DEFINITION) == 0 => Some(Says::Asks),
                _ => None,
            };
            let mut said: Vec<(u64, Says)> =
                entry.meta().iter().filter(|m| names(m.c)).filter_map(|m| Some((m.c, said(m)?))).collect();
            // (A group's signature names a definition, not a demand.)
            for (hash, says) in &mut said {
                if entry.sig().iter().any(|signature| signature.c == *hash) {
                    *says = Says::Defines;
                }
            }
            let key = if said.is_empty() { String::new() } else { stable(&String::from_utf8_lossy(key)) };
            let known = newer.contains(key.as_str());
            said.into_iter().filter(move |_| !known).map(move |(hash, says)| (key.clone(), hash, says))
        })
        .collect();
    found.extend(recorded);
    // A name counts only if nothing else defines it.
    let mut spoiled: FxHashSet<u64> = of.iter().filter(|(_, goal)| goal.is_none()).map(|(&hash, _)| hash).collect();
    let goal_of = |hash: &u64| of.get(hash).copied().flatten();
    for (key, hash, _) in found.iter().filter(|(.., says)| matches!(says, Says::Defines)) {
        if goal_of(hash).is_none_or(|k| goals[k].key != *key) {
            spoiled.insert(*hash);
        }
    }
    let lengths = texts.keys().fold(0u64, |lengths, name| lengths | 1 << (name.len() % 64));
    let text = |name: &[u8]| (lengths >> (name.len() % 64) & 1 != 0).then(|| texts.get(name).copied()).flatten();
    // An object, a library or an option can define a name ahead of all archives.
    let of_archive = |key: &str| archive_of(key).is_some_and(|of| archives.places.contains_key(of));
    let defines = found.iter().filter(|(key, _, says)| matches!(says, Says::Defines) && !of_archive(key));
    let mut elsewhere: FxHashSet<u64> = defines.map(|&(_, hash, _)| hash).collect();
    elsewhere.extend(shelf.assigned().iter().filter_map(|name| text(name)));
    // Which archive comes first of those with a member that defines a name, and which goal that member is.
    let scripts = bald_elf_replace_places::Scripts::read(par, shelf).ok()?;
    let mut first: FxHashMap<u64, (usize, Option<usize>)> = FxHashMap::default();
    // (The tables are read on every core: a Rust link has a thousand.)
    let mapped = archives.paths.iter().map(|&(path, _)| Some((path, shelf.others.mapped(shelf.others.now(path)).1?)));
    let mapped: Vec<(&str, &[u8])> = mapped.collect::<Option<_>>()?;
    let symbols = |&(_, data): &(&str, &[u8])| -> Option<Vec<(u64, usize)>> {
        Some(bald_ar::gnu_symbols(data)?.filter_map(|(name, header)| Some((text(name)?, header))).collect())
    };
    let listed: Vec<Vec<(u64, usize)>> = par.iter(&mapped).map(symbols).collect::<Option<_>>()?;
    for (&(path, _), symbols) in mapped.iter().zip(listed) {
        // (Where a script may name it is asked once: LLVM's archives hold most of the names.)
        let place = std::cell::LazyCell::new(|| (scripts.earliest(shelf, path), scripts.certain(shelf, path)));
        for (hash, header) in symbols {
            if goal_of(&hash).is_none_or(|k| (goals[k].archive, goals[k].header) != (path, header)) {
                spoiled.insert(hash);
            }
            let (at, certain) = *place;
            let goal = goals.iter().position(|goal| (goal.archive, goal.header) == (path, header));
            let goal = goal.filter(|_| certain);
            let sooner = first.entry(hash).or_insert((at, goal));
            match at.cmp(&sooner.0) {
                std::cmp::Ordering::Less => *sooner = (at, goal),
                std::cmp::Ordering::Equal if sooner.1 != goal => sooner.1 = None,
                std::cmp::Ordering::Equal | std::cmp::Ordering::Greater => {}
            }
        }
    }
    for (_, data) in shelf.others.all(par).ok()? {
        let data = (*data)?;
        if data.get(16..18) != Some(&ET_DYN.to_le_bytes()[..]) {
            continue;
        }
        let elf = Elf::parse(data)?;
        let Some(table) = elf.sections.iter().position(|section| section.kind == SHT_DYNSYM) else { continue };
        for symbol in elf.symbols(par, table)? {
            if symbol.binding() != STB_LOCAL && symbol.shndx != u32::from(SHN_UNDEF) {
                elsewhere.extend(text(elf.symbol_name(table, symbol)?));
            }
        }
    }
    if !shelf.others.loose_defining(par, &|name| texts.contains_key(name)).ok()?.is_empty() {
        return None;
    }
    spoiled.extend(&elsewhere);
    let mut out: Vec<(bool, Vec<String>)> = goals.iter().map(|_| (false, Vec::new())).collect();
    for (key, hash, _) in found.into_iter().filter(|(.., says)| matches!(says, Says::Asks)) {
        // An object ahead of all archives with the name has the first one's member loaded. Nothing else defines it by then.
        if let Some(&(_, Some(k))) = first.get(&hash).filter(|_| !elsewhere.contains(&hash) && !key.ends_with(')')) {
            out[k].0 |= shelf.order.get(&key).is_some_and(|&at| at < goals[k].at);
        }
        let Some(k) = goal_of(&hash).filter(|_| !spoiled.contains(&hash)) else { continue };
        // GNU ld takes a member only for what was asked for when it comes to the archive, or by another member of it.
        let in_time = |place: Option<usize>, last: usize| place.is_some_and(|at| shelf.context.lld() || at <= last);
        match archive_of(&key).filter(|_| key.ends_with(')')) {
            Some(_) if key == goals[k].key => {}
            Some(archive) => {
                let asks = archives.places.get(archive).copied().flatten();
                if in_time(asks, goals[k].at) {
                    out[k].1.push(key);
                }
            }
            None => out[k].0 |= in_time(shelf.order.get(&key).map(|at| at + 1), goals[k].at),
        }
    }
    Some(out)
}
