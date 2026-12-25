//! What a changed object asks of the inputs a link loads when asked.
//!
//! An archive member, or an object between `--start-lib` and `--end-lib`,
//! is loaded when a name it defines is first asked for, and the order they
//! are loaded in is the order of their initializers and of their entries
//! in a table the program walks. An edit that changes what an object asks
//! for, or in what order, can have a full link load one sooner, later or
//! not at all; a patch leaves each where it is. So where the names a
//! changed object leaves undefined are not what they were, in the order
//! they were, none of those that differ may be one an input with a part in
//! such an ordered section defines. The order also decides between weak
//! definitions of one name.
mod copies;
pub mod initializers;
mod interleaved;
use bald_elf_replace::Changed;
use bald_elf_replace_elf::{Elf, Section};
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_kept_loaded::Edited;
use bald_elf_replace_old::stable;
use bald_elf_replace_state::State;
use bald_elf_types::{ET_REL, SHF_ALLOC, SHN_UNDEF, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_PREINIT_ARRAY, STB_LOCAL};
use bald_input_cache_format::Loaded;
use bald_input_name::{NameHashKeys, name_bytes_hash, name_confirm};
use bald_input_types::GsymMeta;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A name as the cache keeps it: its length and two hashes.
type Key = (u32, u64, u64);

/// Whether a section's entries are in the order their objects were loaded
/// in: initializer arrays and their older kinds, and allocated sections
/// the program names itself.
fn by_place(name: &[u8], section: &bald_elf_replace_elf::Section) -> bool {
    let named = bald_elf_types::is_c_identifier(name) || bald_elf_replace_elf::custom::is_custom(name, section.flags);
    let array = matches!(section.kind, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY)
        || [&b".ctors"[..], b".dtors", b".init", b".fini"].iter().any(|prefix| name.starts_with(prefix));
    section.size != 0 && (array || named && section.flags & SHF_ALLOC != 0)
}

/// Extents of the image's ordered sections, using `coordinate` for their starts.
fn ordered(image: &Image<'_>, coordinate: impl Fn(&Section) -> u64) -> Vec<(u64, u64)> {
    let sections = image.elf.sections.iter().enumerate();
    let placed = sections.filter(|&(i, section)| by_place(image.elf.section_name(i).unwrap_or_default(), section));
    placed.map(|(_, section)| (coordinate(section), section.size)).collect()
}

/// The initializer arrays as the full link laid them out, in the file:
/// the records of inputs no patch has placed are of those, not of the
/// shorter ones a patch may have left.
fn original(state: Option<&State>) -> impl Iterator<Item = (u64, u64)> {
    let arrays = state.into_iter().flat_map(|state| &state.arrays);
    arrays.map(|array| (array.area.offset(), array.origin_size)).filter(|&(_, size)| size != 0)
}

/// Fail if a changed object asks otherwise than it did for a name that an
/// input with a part in an ordered section defines.
pub fn unchanged(
    par: &bald_par::Par,
    (loaded, shelf): (&Loaded<'_>, &Shelf<'_, '_, '_>),
    image: &Image<'_>,
    state: Option<&State>,
    changed: &[Changed<'_>],
    (keys, eager): (&NameHashKeys, &FxHashMap<String, usize>),
    gnu_static: bool,
) -> Result<(), String> {
    let key = |name: &[u8]| (name.len() as u32, name_bytes_hash(name), name_confirm(keys, name));
    let wanted: FxHashSet<&str> = changed.iter().filter(|c| c.old.present.is_none()).map(|c| c.key.as_str()).collect();
    let recorded: Vec<_> = loaded.index.iter().collect();
    let entries: FxHashMap<String, _> = par
        .iter(&recorded)
        .filter_map(|&(key, entry)| {
            let key = stable(std::str::from_utf8(key).ok()?);
            wanted.contains(key.as_str()).then_some((key, entry))
        })
        .collect();
    // The names asked for no longer, newly, or in another order.
    let mut differing: FxHashSet<Key> = FxHashSet::default();
    // What each object that asks otherwise asked for, and asks for now, in turn.
    let mut requests: Vec<(Vec<Key>, Vec<Key>)> = Vec::new();
    // Whether all of them come before the archives.
    let mut ahead = true;
    let mut dropped: FxHashSet<Key> = FxHashSet::default();
    // What inputs that are loaded when asked define newly, or no longer.
    let mut redefined: FxHashSet<Key> = FxHashSet::default();
    let mut interleaved = FxHashMap::default();
    let mut current: FxHashMap<&str, Edited> = FxHashMap::default();
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        let now: Vec<Key> = bald_elf_replace_demand::requests(&c.object).map(&key).collect();
        let defined = 1 << 19 | 1 << 20 | GsymMeta::REPLACE_FULL_LINK;
        let placed = state.and_then(|state| state.objects.iter().find(|object| object.key == c.key));
        let globals = c.object.symbols.iter().enumerate();
        let globals = globals.filter(|(_, s)| s.binding() != STB_LOCAL && s.shndx != u32::from(SHN_UNDEF));
        let edited = Edited {
            asks: now.clone(),
            defines: globals.map(|(i, _)| key(c.object.symbol_name(i))).collect(),
            defined: placed.iter().flat_map(|object| &object.names).map(|name| key(&name.name)).collect(),
        };
        // A name it newly defines may answer what had another input loaded.
        let recorded = entries.get(&c.key).filter(|_| placed.is_none());
        let had = recorded.iter().flat_map(|entry| entry.meta()).filter(|m| m.flags & defined & !(1 << 19) != 0);
        let spare = placed.iter().flat_map(|object| &object.spare).map(|name| key(name));
        let had: FxHashSet<Key> = had.map(|m| (m.len, m.h, m.c)).chain(spare).collect();
        dropped.extend(edited.defines.iter().filter(|name| !had.contains(name) && !edited.defined.contains(name)));
        if !eager.contains_key(&c.key) {
            redefined
                .extend(edited.defines.iter().filter(|name| !had.contains(name) && !edited.defined.contains(name)));
            redefined.extend(had.iter().chain(&edited.defined).filter(|name| !edited.defines.contains(name)));
        }
        current.insert(c.key.as_str(), edited);
        let was: Vec<Key> = match (placed, entries.get(&c.key)) {
            (Some(object), _) => bald_elf_replace_demand::strong_requests(object).map(&key).collect(),
            (None, Some(entry)) => {
                (entry.meta().iter()).filter(|m| m.flags & defined == 0).map(|m| (m.len, m.h, m.c)).collect()
            }
            (None, None) => Vec::new(),
        };
        if was == now {
            continue;
        }
        let (old, new): (FxHashSet<Key>, FxHashSet<Key>) =
            (was.iter().copied().collect(), now.iter().copied().collect());
        let common = |list: &[Key], other: &FxHashSet<Key>| -> Vec<Key> {
            list.iter().copied().filter(|key| other.contains(key)).collect()
        };
        dropped.extend(old.difference(&new));
        if gnu_static && let Some(&at) = eager.get(&c.key) {
            for &name in old.symmetric_difference(&new) {
                interleaved.entry(name).and_modify(|first: &mut usize| *first = (*first).min(at)).or_insert(at);
            }
        }
        if common(&was, &new) == common(&now, &old) {
            differing.extend(old.symmetric_difference(&new));
        } else {
            differing.extend(old.union(&new));
        }
        ahead &= bald_elf_replace_demand::archive::ahead(shelf.order, &c.key);
        requests.push((was, now));
    }
    interleaved::check(shelf, changed, &interleaved)?;
    // An input the link loaded because a name it defines was asked for,
    // which no command line names outright: a thin archive's member, or an
    // object between `--start-lib` and `--end-lib` (a regular archive's is
    // followed through the selection the link made). One a name the edit
    // asks for no longer had loaded may not be loaded by a full link, and
    // a weak reference to what it defines would then find nothing.
    // (A codegen unit rustc stopped making, whose bytes have no hash, is no
    // longer on the command line, yet was never asked for.)
    let gone: FxHashSet<&str> = changed.iter().filter(|c| c.hash == 0).map(|c| c.key.as_str()).collect();
    let asked_for = |path: &[u8]| {
        std::str::from_utf8(path).is_ok_and(|path| {
            let key = stable(path);
            !path.ends_with(')') && !eager.contains_key(key.as_str()) && !gone.contains(key.as_str())
        })
    };
    let patched = |k: &str| {
        state?
            .objects
            .iter()
            .find(|o| o.key == k)
            .map(|o| bald_elf_replace_demand::strong_requests(o).map(key).collect())
    };
    let others = |wanted: &FxHashSet<Key>| -> Result<FxHashSet<Key>, String> {
        let mut names = bald_elf_replace_unloaded::defining(par, (shelf, changed), wanted, key)?;
        names.extend(image.import_names(par).into_iter().map(key));
        Ok(names)
    };
    let paths: Vec<(&[u8], _)> = recorded.iter().map(|&(&path, entry)| (path, entry)).collect();
    bald_elf_replace_kept_loaded::dropped(par, &paths, &dropped, &asked_for, (&current, &patched, &stable), others)?;
    // An object a patch has placed is recorded as it was: what it defines
    // now is in the patches' own record, which does not say where. One the
    // command line names outright is loaded whatever asks for it.
    let held: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let loaded_when_asked = |object: &&bald_elf_replace_state::Object| {
        !held.contains(object.key.as_str()) && !eager.contains_key(object.key.as_str())
    };
    // A regular archive's member is followed through the selection the
    // link made, as one no patch has placed is: what the edit asks of it
    // matters only if it has a part in an ordered section, which is where
    // the patch that placed it left it.
    let tables = ordered(image, |section| section.addr);
    let in_table = |&(at, size, _): &(u64, u64, bool)| {
        tables.iter().any(|&(start, length)| at < start + length && start < at + size.max(1))
    };
    let ordered_or_loose =
        |object: &&bald_elf_replace_state::Object| !object.key.ends_with(')') || object.ranges.iter().any(in_table);
    // One that patches only added sections to is as the link recorded it,
    // its initializers where the link put them: the record tells below, as
    // it does of one no patch has placed.
    let as_recorded = |object: &bald_elf_replace_state::Object| {
        let member = object.present.is_some() && object.key.ends_with(')');
        member && recorded.iter().any(|(path, _)| ***path == *object.key.as_bytes())
    };
    let placed = state.iter().flat_map(|state| &state.objects).filter(loaded_when_asked).filter(ordered_or_loose);
    let asked =
        |object: &&bald_elf_replace_state::Object| object.names.iter().any(|name| differing.contains(&key(&name.name)));
    if placed.filter(asked).any(|object| !as_recorded(object)) {
        return Err("the edit changes what it asks of an input a patch has placed".into());
    }
    let mut ordered = ordered(image, |section| section.offset);
    ordered.extend(original(state));
    // A bit of each name's hash rules most names out.
    let bits = differing.iter().fold(0u64, |bits, key| bits | 1 << (key.2 % 64));
    let defines = |entry: &bald_input_cache_format::EntryView<'_>| {
        let may = |m: &&GsymMeta| m.flags & 1 << 20 != 0 && bits >> (m.c % 64) & 1 != 0;
        entry.meta().iter().filter(may).any(|m| differing.contains(&(m.len, m.h, m.c)))
    };
    // `--warn-backrefs` names the object whose reference extracts an input,
    // which can now be another, or one after the archive.
    if !differing.is_empty() && shelf.context.diagnostics.is_some_and(|diagnostics| diagnostics.warns_backrefs()) {
        let on_demand = |path: &[u8]| std::str::from_utf8(path).is_ok_and(|path| !eager.contains_key(&stable(path)));
        let defines_now = |c: &Changed<'_>| {
            let globals = c.object.symbols.iter().enumerate();
            let mut defined = globals.filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.in_section());
            defined.any(|(i, _)| differing.contains(&key(c.object.symbol_name(i))))
        };
        if par.iter(&recorded).any(|&(path, entry)| defines(entry) && on_demand(path))
            || changed.iter().any(|c| on_demand(c.key.as_bytes()) && defines_now(c))
        {
            return Err("the edit changes what it asks of an input --warn-backrefs reports on".into());
        }
    }
    // One the command line names outright loads where it is named, whatever
    // asks for what it defines.
    let named = |path: &[u8]| std::str::from_utf8(path).is_ok_and(|path| eager.contains_key(stable(path).as_str()));
    let asked = |name: &Key| redefined.contains(name);
    // GNU ld takes an archive's members in the order of its index, whichever of the objects ahead of the archives ask for
    // a name, and in whatever order: it matters only whether any does.
    let mut sooner_or_later = std::borrow::Cow::Borrowed(&differing);
    if !shelf.context.lld() && ahead && !differing.is_empty() {
        let (was, now): (FxHashSet<Key>, FxHashSet<Key>) = (
            requests.iter().flat_map(|of| &of.0).copied().collect(),
            requests.iter().flat_map(|of| &of.1).copied().collect(),
        );
        let others = bald_elf_replace_demand::archive::still_requested(shelf, changed, &[]);
        sooner_or_later.to_mut().retain(|name| was.contains(name) != now.contains(name) && !others.contains(&name.2));
    }
    let placed_now = |object: &bald_elf_replace_state::Object| {
        !named(object.key.as_bytes()) && object.names.iter().any(|name| sooner_or_later.contains(&key(&name.name)))
    };
    let shifted = |entry: &bald_input_cache_format::EntryView<'_>| {
        entry.meta().iter().any(|m| m.flags & 1 << 20 != 0 && sooner_or_later.contains(&(m.len, m.h, m.c)))
    };
    let strong = |m: &&GsymMeta| m.flags & (1 << 19 | 1 << 20 | GsymMeta::REPLACE_FULL_LINK) == 0;
    // An input can load sooner or later because of what it defines now, with all that it asks for.
    let moves = !redefined.is_empty()
        && (current.values().any(|c| c.asks.iter().any(asked))
            || (state.iter().flat_map(|state| &state.objects))
                .any(|object| bald_elf_replace_demand::strong_requests(object).any(|name| asked(&key(name))))
            || (par.iter(&recorded))
                .any(|&(_, entry)| entry.meta().iter().filter(strong).any(|m| asked(&(m.len, m.h, m.c)))));
    let shifts = moves
        || !sooner_or_later.is_empty()
            && (state.iter().flat_map(|state| &state.objects).any(placed_now)
                || par.iter(&recorded).any(|&(path, entry)| shifted(entry) && !named(path)));
    if shifts {
        let names = sooner_or_later.union(&redefined).copied().collect();
        let shifted = copies::Shifted::find(par, &recorded, (shelf, changed), (&current, names), eager);
        let ahead = |path: &str| bald_elf_replace_demand::archive::ahead(eager, &stable(path));
        if copies::contested(par, &shifted, (shelf, changed), ahead)? {
            return Err("the edit may change which of several weak definitions the link loads first".into());
        }
        let contested = bald_elf_replace_unloaded::contended(par, shelf, changed, &shifted.names())?;
        if !contested.is_empty()
            && (shelf.context.lld() || !bald_elf_replace_scans::settled(par, shelf, changed, &contested))
        {
            return Err("the edit may change when the link asks for what a member defines that it did not load".into());
        }
    }
    if ordered.is_empty() || differing.is_empty() && !moves {
        return Ok(());
    }
    // An input whose record does not say where it is may be anywhere.
    let placed_in_order = |entry: &bald_input_cache_format::EntryView<'_>| {
        bald_input_cache_fingerprint::decode_patch_blob(entry.patch()).is_none_or(|blob| {
            let within = |&(at, size): &(u64, u64)| {
                ordered.iter().any(|&(start, length)| at < start + length && start < at + size.max(1))
            };
            blob.jobs.values().any(within)
        })
    };
    const ORDERED: &str = "the edit changes what it asks of an input whose place in the link orders its initializers";
    // (Archives and libraries have records, too, but no place.)
    let object = |path: &[u8], entry: &bald_input_cache_format::EntryView<'_>| {
        path.ends_with(b")") || bald_input_cache_fingerprint::decode_patch_blob(entry.patch()).is_some()
    };
    if moves {
        let ordered: Vec<&str> = (par.iter(&recorded))
            .filter(|&&(path, entry)| object(path, entry) && placed_in_order(entry))
            .filter_map(|&(path, _)| std::str::from_utf8(path).ok())
            .collect();
        let has = |object: &bald_elf_replace_object::Object<'_>| {
            object.elf.sections.iter().enumerate().any(|(i, section)| by_place(object.section_name(i), section))
        };
        let gained = changed.iter().filter(|c| has(&c.object)).map(|c| c.key.as_str());
        let patched = state.iter().flat_map(|state| &state.objects);
        let patched = patched.filter(|object| object.ranges.iter().any(in_table)).map(|object| object.key.as_str());
        if may_move(shelf, &ordered, gained.chain(patched), eager) {
            return Err(ORDERED.into());
        }
    }
    if differing.is_empty() {
        return Ok(());
    }
    // An edited input that a patch gave its first initializer: its record,
    // the full link's, has none.
    let gained = |object: &&bald_elf_replace_state::Object| {
        let recorded = entries.get(&object.key).is_some_and(|entry| placed_in_order(entry));
        held.contains(object.key.as_str())
            && !eager.contains_key(object.key.as_str())
            && object.ranges.iter().any(in_table)
            && !recorded
    };
    let gained = state.iter().flat_map(|state| &state.objects).filter(gained);
    if gained.flat_map(|object| &object.names).any(|name| differing.contains(&key(&name.name))) {
        return Err(ORDERED.into());
    }
    // A link loads such an input where an object first asks for a name it
    // defines: the inputs with initializers load in the order of the
    // objects' first requests of each. A name asked for after another the
    // same input defines changes nothing; one that comes first, or the
    // first that goes, may.
    if par.iter(&recorded).any(|&(path, entry)| defines(entry) && !named(path) && placed_in_order(entry)) {
        let asked: FxHashSet<Key> = requests.iter().flat_map(|(was, now)| was.iter().chain(now)).copied().collect();
        let defined = |entry: &bald_input_cache_format::EntryView<'_>| -> FxHashSet<Key> {
            let keys = entry.meta().iter().filter(|m| m.flags & 1 << 20 != 0).map(|m| (m.len, m.h, m.c));
            keys.filter(|key| asked.contains(key)).collect()
        };
        let initializing: Vec<(&str, FxHashSet<Key>)> = (par.iter(&recorded))
            .filter(|&&(name, _)| !named(name))
            .filter_map(|&(name, entry)| Some((std::str::from_utf8(name).ok()?, entry, defined(entry))))
            .filter(|(_, entry, defined)| !defined.is_empty() && placed_in_order(entry))
            .map(|(name, _, defined)| (name, defined))
            .collect();
        // An archive's member is loaded when the link comes to the
        // archive, if anything loaded by then asks for a name it defines:
        // where an unchanged object the command line names before the
        // archive does, the member loads then whatever the changed
        // objects ask, in the archive's own order. It is the archive's
        // only one with initializers: its place among the others' is as it
        // was.
        let mut of_archive: FxHashMap<&str, usize> = FxHashMap::default();
        for archive in initializing.iter().filter_map(|(name, _)| archive_of(name)) {
            *of_archive.entry(archive).or_default() += 1;
        }
        let alone: Vec<(&str, usize)> = (initializing.iter())
            .filter_map(|&(name, _)| {
                let archive = archive_of(name).filter(|archive| of_archive[archive] == 1)?;
                Some((name, *eager.get(stable(archive).as_str())?))
            })
            .collect();
        let settled = asked_before(par, shelf, &recorded, &alone, (&held, eager, keys));
        // Which of the rest define each name, in order.
        let mut definers: FxHashMap<Key, Vec<usize>> = FxHashMap::default();
        for (input, (_, defined)) in initializing.iter().enumerate().filter(|(_, (name, _))| !settled.contains(name)) {
            defined.iter().for_each(|&key| definers.entry(key).or_default().push(input));
        }
        let loads = |list: &[Key]| {
            let mut seen: FxHashSet<usize> = FxHashSet::default();
            let inputs = list.iter().filter_map(|key| definers.get(key)).flatten().copied();
            inputs.filter(|&input| seen.insert(input)).collect::<Vec<_>>()
        };
        if requests.iter().any(|(was, now)| loads(was) != loads(now)) {
            return Err(ORDERED.into());
        }
    }
    // An object between `--start-lib` and `--end-lib` has no record: it is
    // read for what it defines, and whether it has such a section.
    let machine = image.elf.header.machine.to_le_bytes();
    let lengths: FxHashSet<u32> = differing.iter().map(|key| key.0).collect();
    // `None` unless it defines one of the names: then whether it has such
    // a section, and the names it could give the image to export.
    type Loose = Option<(bool, Vec<Vec<u8>>)>;
    let loose = |par: &bald_par::Par, (_, data): &(String, Option<&[u8]>)| -> Result<Loose, String> {
        let relocatable = |data: &&[u8]| {
            data.get(16..18) == Some(&ET_REL.to_le_bytes()[..]) && data.get(18..20) == Some(&machine[..])
        };
        let Some(data) = data.filter(relocatable) else {
            return Ok(None);
        };
        let Some(elf) = Elf::parse(data) else {
            return Err("an input a link loads when asked is unreadable".into());
        };
        let Some(table) = elf.sections.iter().position(|section| section.kind == bald_elf_types::SHT_SYMTAB) else {
            return Ok(None);
        };
        let symbols = elf.symbols(par, table).ok_or("an input a link loads when asked has unreadable symbols")?;
        let placed = |(i, section): (usize, &bald_elf_replace_elf::Section)| {
            by_place(elf.section_name(i).unwrap_or_default(), section)
        };
        // Hashed only if as long as one of the names: most are not.
        let defines = |symbol: &bald_elf_replace_elf::Symbol| {
            let name = elf.symbol_name(table, *symbol).unwrap_or_default();
            let global = symbol.binding() != STB_LOCAL && symbol.in_section();
            global && lengths.contains(&(name.len() as u32)) && differing.contains(&key(name))
        };
        if !symbols.iter().any(defines) {
            return Ok(None);
        }
        let visible = |symbol: &bald_elf_replace_elf::Symbol| {
            let global = symbol.binding() != STB_LOCAL && symbol.in_section() && matches!(symbol.visibility(), 0 | 3);
            global.then(|| elf.symbol_name(table, *symbol)).flatten().map(<[u8]>::to_vec)
        };
        Ok(Some((elf.sections.iter().enumerate().any(placed), symbols.iter().filter_map(visible).collect())))
    };
    let named = |name: &[u8]| lengths.contains(&(name.len() as u32)) && differing.contains(&key(name));
    let unloaded = shelf.others.loose_defining(par, &named)?;
    for (placed, names) in par.iter(&unloaded).map_par(loose).collect::<Result<Vec<_>, String>>()?.into_iter().flatten()
    {
        if placed {
            return Err(ORDERED.into());
        }
        // Not loaded, it would export nothing.
        if !image.exports(par, &names.iter().map(Vec::as_slice).collect()).is_empty() {
            return Err("the edit changes what it asks of an input whose names the image exports".into());
        }
    }
    Ok(())
}

/// Whether one of the inputs with a part in an ordered section can change places with another: of those that are loaded
/// when asked, there are several, or an object with such a part comes behind the archive of the only one. `ordered` are
/// recorded with one, and `more` have got one from this edit or an earlier patch.
fn may_move<'k>(
    shelf: &Shelf<'_, '_, '_>,
    ordered: &[&str],
    more: impl Iterator<Item = &'k str>,
    eager: &FxHashMap<String, usize>,
) -> bool {
    let keys: FxHashSet<String> = ordered.iter().map(|path| stable(path)).chain(more.map(str::to_owned)).collect();
    let (outright, asked): (Vec<&String>, Vec<&String>) = keys.iter().partition(|key| eager.contains_key(*key));
    let [only] = asked[..] else { return !asked.is_empty() };
    let Some(at) = archive_of(only).and_then(|archive| shelf.place(archive)) else { return true };
    // An object without a global name has no record. The last one of the C library has no initializers.
    let behind = |key: &String| eager.get(key).is_some_and(|&there| there > at);
    let recorded = |key: &String| shelf.loaded.index.contains_key(key.as_bytes());
    let unknown = |key: &&String| behind(key) && key.ends_with(".o") && !key.ends_with("/crtn.o") && !recorded(key);
    outright.into_iter().any(behind) || eager.keys().any(|key| unknown(&key))
}

/// The archive of a member's cache key, `archive(member)`.
fn archive_of(name: &str) -> Option<&str> {
    name.strip_suffix(')').and_then(|name| name.rsplit_once('(')).map(|(archive, _)| archive)
}

/// Those of `members`, each the key of an archive's member with the place of
/// the archive, for which an unchanged object the command line names outright
/// before that place asks (and not weakly) for a name the member defines:
/// `held` holds the changed objects' keys, and `eager` each such object's
/// place.
fn asked_before<'m>(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    recorded: &[(&&[u8], &bald_input_cache_format::EntryView<'_>)],
    members: &[(&'m str, usize)],
    (held, eager, keys): (&FxHashSet<&str>, &FxHashMap<String, usize>, &NameHashKeys),
) -> FxHashSet<&'m str> {
    let mut asked: FxHashSet<&str> = FxHashSet::default();
    if members.is_empty() {
        return asked;
    }
    let key = |name: &[u8]| (name.len() as u32, name_bytes_hash(name), name_confirm(keys, name));
    let places: FxHashMap<&[u8], (&str, usize)> =
        members.iter().map(|&(member, at)| (member.as_bytes(), (member, at))).collect();
    let mut definers: FxHashMap<Key, Vec<(&str, usize)>> = FxHashMap::default();
    for &(name, entry) in recorded {
        let Some(&member) = places.get(*name) else { continue };
        for m in entry.meta().iter().filter(|m| m.flags & 1 << 20 != 0) {
            definers.entry((m.len, m.h, m.c)).or_default().push(member);
        }
    }
    let wanted = bald_elf_replace_filter::Wanted::new(definers.iter().map(|(&key, members)| (key, members)));
    // The objects that name one of those names before a member's archive.
    let paths: Vec<(&str, usize)> = (par.iter(recorded))
        .filter_map(|(path, entry)| {
            let path = std::str::from_utf8(path).ok().filter(|path| !path.ends_with(')'))?;
            let last =
                entry.meta().iter().filter_map(|m| wanted.get(m)).flat_map(|of| of.iter()).map(|of| of.1).max()?;
            let stable = stable(path);
            let place = *eager.get(stable.as_str()).filter(|_| !held.contains(stable.as_str()))?;
            (place < last).then_some((path, place))
        })
        .collect();
    // Its symbols say which requests are not weak, which its record does not.
    // An input rustc renamed is where it is now.
    let renames = shelf.others.changes.cache.rename.iter().flat_map(|rename| &rename.renamed);
    let renamed: FxHashMap<&str, &str> = renames.map(|(cached, now)| (cached.as_str(), now.as_str())).collect();
    for (path, place) in paths {
        if asked.len() == members.len() {
            break;
        }
        let (_, data) = shelf.others.mapped(renamed.get(path).copied().unwrap_or(path));
        let Some((symtab, strtab, first)) = data.and_then(bald_elf_replace_elf::symbol_tables) else {
            continue;
        };
        for i in first..symtab.len() / bald_elf_replace_elf::SYMBOL_SIZE {
            let symbol = bald_elf_replace_elf::Symbol::read(symtab, i * bald_elf_replace_elf::SYMBOL_SIZE);
            let strong =
                symbol.filter(|s| s.shndx == u32::from(SHN_UNDEF) && s.binding() == bald_elf_types::STB_GLOBAL);
            let name = strong.and_then(|s| bald_elf_replace_elf::string(strtab, s.name));
            let of = name.and_then(|name| definers.get(&key(name)));
            asked.extend(of.into_iter().flatten().filter(|&&(_, at)| place < at).map(|&(member, _)| member));
        }
    }
    asked
}

/// Command-line positions of eagerly loaded files, by their stable keys.
pub fn positions(inputs: &[bald_args_common::Input<'_>]) -> FxHashMap<String, usize> {
    use bald_args_common::InputKind::{File, Framework, Lib, NativeFile, ScriptFile};
    eager_positions(inputs.iter().enumerate().filter_map(|(at, input)| match &input.kind {
        File(path) if !input.lazy => Some((stable(path), at)),
        File(_) | NativeFile(_) | ScriptFile(_) | Lib(_) | Framework(_) => None,
    }))
}

/// The first occurrence controls whether an unchanged earlier object must
/// already have loaded a member. A later repeated archive cannot prove it.
pub fn eager_positions(inputs: impl Iterator<Item = (String, usize)>) -> FxHashMap<String, usize> {
    let mut positions = FxHashMap::default();
    for (name, at) in inputs {
        positions.entry(name).or_insert(at);
    }
    positions
}

#[cfg(test)]
mod tests {
    use bald_elf_replace_demand::strong_requests;
    use bald_elf_replace_state::{Object, State};

    #[test]
    fn reference_strength_changes_survive_state_and_affect_request_order() {
        let object = Object {
            undefined: vec![b"f".to_vec(), b"g".to_vec()],
            weak_undefined: vec![b"f".to_vec()],
            ..Object::default()
        };
        let state = State { objects: vec![object], ..State::default() };
        let mut state = State::decode(&state.encode()).unwrap();
        let key = |name: &[u8]| (name.len() as u32, u64::from(name[0]), 0);
        assert_eq!(strong_requests(&state.objects[0]).map(key).collect::<Vec<_>>(), [key(b"g")]);
        state.objects[0].weak_undefined.clear();
        assert_eq!(strong_requests(&state.objects[0]).map(key).collect::<Vec<_>>(), [key(b"f"), key(b"g")]);
    }
}
