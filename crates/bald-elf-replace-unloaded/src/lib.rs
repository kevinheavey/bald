//! An input that is loaded when asked, a member of an archive, can be loaded sooner or later after an edit: something
//! asks for it that did not, or it defines a name that was asked for before. Then all that it asks for is asked for
//! sooner or later too, and what defines those names may be another member.
use bald_elf_replace::Changed;
use bald_elf_replace_demand::archive::{loose_definitions, selected};
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_elf_replace_places::Scripts;
use bald_elf_types::STB_LOCAL;
use bald_input_name::name_confirm;
use rustc_hash::{FxHashMap, FxHashSet};

/// Which names of the inputs that can load at another time, by the hash that the records have.
#[derive(Clone, Copy)]
pub enum Side {
    /// Those that they ask for strongly.
    Asks,
    Defines,
    /// Those that any input of the link asks for strongly.
    AllAsks,
}

/// Passes on the names of one side.
pub type Names<'n> = &'n dyn Fn(Side, &mut dyn FnMut(u64));

/// The names, with their hashes, for which a member that the link did not load can load now: one is enough in an LLD
/// link. The member defines a name that is asked for, and that is asked for or defined sooner or later than it was
/// (`names`), and nothing ahead of every archive defines the name. The link then loads that member if it comes to it
/// before anything defines the name. LLD comes to the first member that has the name. GNU ld goes through the archives
/// in turn, so not if a member that is loaded from an earlier archive defines it.
pub fn contended<'a>(
    par: &bald_par::Par,
    shelf: &'a Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    names: Names<'_>,
) -> Result<Vec<(u64, &'a [u8])>, String> {
    let archives =
        shelf.loaded.index.iter().filter(|(_, entry)| entry.nsyms == 0 && entry.patch().starts_with(b"BELFAR"));
    let scripts = Scripts::read(par, shelf)?;
    let mut archives: Vec<(usize, bool, &str)> = (archives.filter_map(|(key, _)| std::str::from_utf8(key).ok()))
        .map(|path| (scripts.earliest(shelf, path), scripts.certain(shelf, path), path))
        .collect();
    // The members that the link loaded or a patch has placed since. The name of a codegen unit can differ from the one on
    // record, which takes longer to compare.
    let members = shelf.loaded.index.keys().filter(|key| key.ends_with(b")"));
    let recorded = members.filter_map(|key| std::str::from_utf8(key).ok());
    let placed = shelf.state.iter().flat_map(|state| &state.objects).map(|object| object.key.as_str());
    let edits = changed.iter().map(|c| c.key.as_str());
    let same: FxHashSet<(&str, &str)> = recorded.chain(placed).chain(edits).filter_map(split).collect();
    let taken = std::cell::LazyCell::new(|| selected(par, shelf, changed).0);
    archives.sort_unstable();
    // The names that the members left out define, by the hashes that the records have, with the first place of each.
    let mut read = Vec::with_capacity(archives.len());
    let mut unloaded: FxHashMap<u64, (&[u8], usize)> = FxHashMap::default();
    for (at, certain, path) in archives {
        let (_, data) = shelf.others.mapped(shelf.others.now(path));
        let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
        let Some(symbols) = bald_ar::gnu_symbols(data) else {
            return Err(format!("{path} has no readable index"));
        };
        let members = bald_elf_archive_patch::regular_members(data).ok_or("an archive is malformed")?;
        let mut left = FxHashSet::default();
        for (name, body) in members {
            let unit = || name.contains(".rcgu.") && taken.contains(&stable(&format!("{path}({name})")));
            if !same.contains(&(path, name)) && !unit() {
                // (A member's bytes follow its header.)
                left.insert((body.as_ptr() as usize).wrapping_sub(data.as_ptr() as usize + 60));
            }
        }
        // The symbols of a member are next to each other.
        let mut last = (usize::MAX, false);
        for (name, header) in symbols.into_iter().filter(|_| !left.is_empty()) {
            if last.0 != header {
                last = (header, left.contains(&header));
            }
            if last.1 {
                unloaded.entry(name_confirm(shelf.keys, name)).or_insert((name, at));
            }
        }
        read.push((data, left, certain));
    }
    if unloaded.is_empty() {
        return Ok(Vec::new());
    }
    let bits = unloaded.keys().fold(0u64, |bits, hash| bits | 1 << (hash % 64));
    let known = |hash: u64| bits >> (hash % 64) & 1 != 0 && unloaded.contains_key(&hash);
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let mut wanted: FxHashSet<u64> = FxHashSet::default();
    names(Side::Asks, &mut |hash| {
        if known(hash) {
            wanted.insert(hash);
        }
    });
    let mut offered: FxHashSet<u64> = FxHashSet::default();
    names(Side::Defines, &mut |hash| {
        if known(hash) && !wanted.contains(&hash) {
            offered.insert(hash);
        }
    });
    if !offered.is_empty() {
        names(Side::AllAsks, &mut |hash| {
            if offered.contains(&hash) {
                wanted.insert(hash);
            }
        });
    }
    if wanted.is_empty() {
        return Ok(Vec::new());
    }
    let ahead = loose_definitions(shelf, &FxHashSet::default());
    wanted.retain(|hash| !ahead.contains(hash));
    if !shelf.context.lld() {
        let edited: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
        let objects = shelf.state.iter().flat_map(|state| &state.objects);
        let placed: FxHashSet<&str> = objects.map(|object| object.key.as_str()).collect();
        let mut defined = |key: &str, names: &mut dyn Iterator<Item = u64>| {
            let mut names = names.filter(|hash| wanted.contains(hash)).peekable();
            if names.peek().is_none() {
                return;
            }
            let Some(at) = split(key).and_then(|(path, _)| scripts.once(path)) else { return };
            let names: Vec<u64> =
                names.filter(|hash| unloaded.get(hash).is_some_and(|&(_, there)| at < there)).collect();
            names.iter().for_each(|hash| {
                wanted.remove(hash);
            });
        };
        for c in changed {
            let globals = c.object.symbols.iter().enumerate();
            let globals = globals.filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.in_section());
            defined(&c.key, &mut globals.map(|(i, _)| hash(c.object.symbol_name(i))));
        }
        for object in shelf.state.iter().flat_map(|state| &state.objects) {
            if !edited.contains(object.key.as_str()) {
                defined(&object.key, &mut object.names.iter().map(|name| hash(&name.name)));
            }
        }
        for (path, entry) in shelf.loaded.index.iter().filter(|(path, _)| path.ends_with(b")")) {
            let names = entry.meta().iter().filter(|m| m.flags & 1 << 20 != 0 && known(m.c)).map(|m| m.c);
            let mut names = names.peekable();
            let Ok(path) = std::str::from_utf8(path) else { continue };
            if names.peek().is_some() {
                let key = stable(path);
                if !edited.contains(key.as_str()) && !placed.contains(key.as_str()) {
                    defined(path, &mut names);
                }
            }
        }
        return Ok(wanted.iter().map(|hash| (*hash, unloaded[hash].0)).collect());
    }
    let mut wanted: FxHashSet<&[u8]> = wanted.iter().filter_map(|hash| Some(unloaded.get(hash)?.0)).collect();
    for (data, left, certain) in read {
        let mut seen: FxHashSet<&[u8]> = FxHashSet::default();
        for (name, header) in bald_ar::gnu_symbols(data).into_iter().flatten() {
            if wanted.is_empty() {
                return Ok(Vec::new());
            }
            // (Another archive can be ahead of one that a script names.)
            let first = if certain { wanted.remove(name) } else { wanted.contains(name) && seen.insert(name) };
            if first && left.contains(&header) {
                return Ok(vec![(hash(name), name)]);
            }
        }
    }
    Ok(Vec::new())
}

/// The archive and the member that a key names.
fn split(key: &str) -> Option<(&str, &str)> {
    key.strip_suffix(')')?.rsplit_once('(')
}
