//! An input that is loaded when asked, a member of an archive, can be loaded sooner or later after an edit: something
//! asks for it that did not, or it defines a name that was asked for before. Then all that it asks for is asked for
//! sooner or later too, and what defines those names may be another member.
use bald_elf_replace::Changed;
use bald_elf_replace_demand::archive::{loose_definitions, selected, still_requested};
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_elf_replace_places::Scripts;
use bald_elf_types::{SHN_UNDEF, SHT_SYMTAB, STB_LOCAL, STB_WEAK};
use bald_input_name::name_confirm;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const WEAK: u32 = 1 << 19;
/// What tells a definition from a reference in a record.
const DEFINED: u32 =
    1 << 20 | GsymMeta::GROUPED_DEFINITION | GsymMeta::REPLACE_FULL_LINK | GsymMeta::PLUGIN_IR_DEFINITION;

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

/// The global names that the object at `path` defines.
fn globals<'d>(par: &bald_par::Par, path: &str, data: Option<&'d [u8]>) -> Result<Vec<&'d [u8]>, String> {
    let unreadable = || format!("{path} is unreadable");
    let elf = data.and_then(bald_elf_replace_elf::Elf::parse).ok_or_else(unreadable)?;
    let Some(table) = elf.sections.iter().position(|section| section.kind == SHT_SYMTAB) else {
        return Ok(Vec::new());
    };
    let symbols = elf.symbols(par, table).ok_or_else(unreadable)?.into_iter();
    let defined = symbols.filter(|symbol| symbol.binding() != STB_LOCAL && symbol.shndx != u32::from(SHN_UNDEF));
    defined.map(|symbol| elf.symbol_name(table, symbol).ok_or_else(unreadable)).collect()
}

/// Those of `wanted`, by the key of a name, that a shared library defines, or an input that the link did not load: an
/// archive's member, or an object between `--start-lib` and `--end-lib`.
pub fn defining<K: Copy + Eq + std::hash::Hash + Sync>(
    par: &bald_par::Par,
    (shelf, changed): (&Shelf<'_, '_, '_>, &[Changed<'_>]),
    wanted: &FxHashSet<K>,
    key: impl Fn(&[u8]) -> K + Copy + Sync,
) -> Result<FxHashSet<K>, String> {
    let mut found = shelf.library_names(par, key)?;
    for (path, data) in shelf.others.loose_defining(par, &|name| wanted.contains(&key(name)))? {
        found.extend(globals(par, &path, data)?.into_iter().map(key));
    }
    let (selected, archives) = selected(par, shelf, changed);
    for path in archives {
        let data = shelf.others.mapped(shelf.others.now(path)).1.ok_or_else(|| format!("{path} is unreadable"))?;
        if data.starts_with(bald_ar::THIN_MAGIC) {
            continue;
        }
        let symbols = bald_ar::gnu_symbols(data).ok_or_else(|| format!("{path} has no readable index"))?;
        let mut named = symbols.into_iter().filter(|(name, _)| wanted.contains(&key(name))).peekable();
        if named.peek().is_none() {
            continue;
        }
        let members = bald_elf_archive_patch::regular_members(data).ok_or("an archive is malformed")?;
        // (A member's bytes follow its header.)
        let header = |body: &[u8]| (body.as_ptr() as usize).wrapping_sub(data.as_ptr() as usize + 60);
        let loaded = |name: &str| selected.contains(&stable(&format!("{path}({name})")));
        let left = members.into_iter().filter(|(name, _)| !loaded(name)).map(|(_, body)| header(body));
        let left: FxHashSet<usize> = left.collect();
        found.extend(named.filter(|(_, header)| left.contains(header)).map(|(name, _)| key(name)));
    }
    Ok(found)
}

/// Refuse if an edited object comes to refer weakly to a name that a shared library asks for and a member defines, or
/// does so no longer. In an LLD link the library's request loads the member only if no weak reference came before it.
pub fn weakened(par: &bald_par::Par, shelf: &Shelf<'_, '_, '_>, changed: &[Changed<'_>]) -> Result<(), String> {
    if !shelf.context.lld() {
        return Ok(());
    }
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let mut differing: FxHashSet<u64> = FxHashSet::default();
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        let globals = c.object.symbols.iter().enumerate();
        let weak = globals.filter(|(_, s)| s.binding() == STB_WEAK && s.shndx == u32::from(SHN_UNDEF));
        let now: FxHashSet<u64> = weak.map(|(i, _)| hash(c.object.symbol_name(i))).collect();
        let placed = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == c.key));
        let was: FxHashSet<u64> = match placed {
            Some(object) => object.weak_undefined.iter().map(|name| hash(name)).collect(),
            None => {
                let entry = shelf.loaded.index.get(c.key.as_bytes());
                let metas = entry.iter().flat_map(|entry| entry.meta());
                let weak = metas.filter(|m| m.flags & WEAK != 0 && m.flags & DEFINED == 0);
                weak.map(|m| m.c).collect()
            }
        };
        differing.extend(now.symmetric_difference(&was));
    }
    if differing.is_empty() {
        return Ok(());
    }
    // One that an unchanged object asks for strongly, ahead of the archives, has the member load as it did.
    let settled = still_requested(shelf, changed, &[]);
    let ahead = loose_definitions(shelf, &FxHashSet::default());
    differing.retain(|hash| !settled.contains(hash) && !ahead.contains(hash));
    if differing.is_empty() {
        return Ok(());
    }
    let mut names: FxHashSet<Vec<u8>> = FxHashSet::default();
    for path in selected(par, shelf, changed).1 {
        let data = shelf.others.mapped(shelf.others.now(path)).1.ok_or_else(|| format!("{path} is unreadable"))?;
        let symbols = bald_ar::gnu_symbols(data).ok_or_else(|| format!("{path} has no readable index"))?;
        names.extend(
            symbols.into_iter().map(|(name, _)| name).filter(|n| differing.contains(&hash(n))).map(<[u8]>::to_vec),
        );
    }
    // An object between `--start-lib` and `--end-lib`, or a thin archive's member.
    for (path, entry) in shelf.loaded.index.iter() {
        let has = |m: &GsymMeta| m.flags & 1 << 20 != 0 && differing.contains(&m.c);
        let Ok(path) = std::str::from_utf8(path) else { continue };
        if !path.ends_with(')') && entry.meta().iter().any(has) && !shelf.order.contains_key(&stable(path)) {
            let defined = globals(par, path, shelf.others.mapped(shelf.others.now(path)).1)?.into_iter();
            names.extend(defined.filter(|name| differing.contains(&hash(name))).map(<[u8]>::to_vec));
        }
    }
    if !names.is_empty()
        && let Some(name) = shelf.others.dsos(par, &names)?.undefined.iter().next()
    {
        return Err(format!(
            "a weak reference to {} comes or goes, which a shared library asks for",
            String::from_utf8_lossy(name)
        ));
    }
    Ok(())
}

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
    let taken = match same.iter().any(|(_, name)| name.contains(".rcgu.")) {
        true => selected(par, shelf, changed).0,
        false => FxHashSet::default(),
    };
    archives.sort_unstable();
    let mapped: Vec<_> = (archives.into_iter())
        .map(|(at, certain, path)| (at, certain, path, shelf.others.mapped(shelf.others.now(path)).1))
        .collect();
    let keys = shelf.keys;
    // The members that an archive has left out, and the names that they define. (Read on every core: a Rust link has a
    // thousand archives.)
    type Left<'a> = (&'a [u8], FxHashSet<usize>, bool, usize, Vec<(u64, &'a [u8])>);
    let left_out = |&(at, certain, path, data): &(usize, bool, &str, Option<&'a [u8]>)| -> Result<Left<'a>, String> {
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
        let mut defines = Vec::new();
        for (name, header) in symbols.into_iter().filter(|_| !left.is_empty()) {
            if last.0 != header {
                last = (header, left.contains(&header));
            }
            if last.1 {
                defines.push((name_confirm(keys, name), name));
            }
        }
        Ok((data, left, certain, at, defines))
    };
    let archives: Vec<Left<'a>> = par.iter(&mapped).map(left_out).collect::<Result<_, String>>()?;
    // The names that the members left out define, by the hashes that the records have, with the first place of each.
    let mut read = Vec::with_capacity(archives.len());
    let mut unloaded: FxHashMap<u64, (&[u8], usize)> = FxHashMap::default();
    for (data, left, certain, at, defines) in archives {
        for (hash, name) in defines {
            unloaded.entry(hash).or_insert((name, at));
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
    // Only these names matter below.
    let of_wanted = |&(data, ..): &(&'a [u8], FxHashSet<usize>, bool)| -> Vec<(&'a [u8], usize)> {
        bald_ar::gnu_symbols(data).into_iter().flatten().filter(|(name, _)| wanted.contains(name)).collect()
    };
    let listed: Vec<_> = par.iter(&read).map(of_wanted).collect();
    for ((_, left, certain), symbols) in read.into_iter().zip(listed) {
        let mut seen: FxHashSet<&[u8]> = FxHashSet::default();
        for (name, header) in symbols {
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
