use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_index::prefetch_name;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_inputs_tables::{Tables, sought::Sought};
use bald_elf_types::{SHN_UNDEF, STB_LOCAL, STB_WEAK};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// The global names that the cached link's loose objects ahead of every
/// archive defined, as the cache's name hashes: an object a patch placed by its record, any other
/// by the cache's. A member is extracted for a name nothing before it
/// defines, so none was for these; a changed object's new definition of
/// one, as rustc's moving a generic instance between codegen units makes,
/// extracts or drops no member. Those of the objects `without` are left out.
pub fn loose_definitions(shelf: &Shelf<'_, '_, '_>, without: &FxHashSet<&str>) -> FxHashSet<u64> {
    let ahead = |key: &str| ahead(shelf.order, key) && !without.contains(key);
    let placed: FxHashMap<&str, &bald_elf_replace_state::Object> =
        (shelf.state.iter().flat_map(|s| &s.objects)).map(|o| (o.key.as_str(), o)).collect();
    // In a section: GNU ld extracts a member to define a common one.
    let defines = |m: &&bald_input_types::GsymMeta| m.flags & (1 << 20) != 0;
    let mut defined: FxHashSet<u64> = (shelf.loaded.index.iter())
        .filter_map(|(key, entry)| {
            let key = std::str::from_utf8(key).ok().filter(|key| key.ends_with(".o"))?;
            let key = bald_elf_replace_old::stable(key);
            (!placed.contains_key(key.as_str()) && ahead(&key)).then_some(entry)
        })
        .flat_map(|entry| entry.meta().iter().filter(defines).map(|m| m.c))
        .collect();
    let objects = placed.values().filter(|o| !o.key.ends_with(')') && ahead(&o.key));
    let names =
        objects.flat_map(|o| o.names.iter().map(|n| n.name.as_slice()).chain(o.spare.iter().map(Vec::as_slice)));
    defined.extend(names.map(|name| bald_input_name::name_confirm(shelf.keys, name)));
    defined
}

/// Where the link's first input that is not an object read outright is
/// (an archive, library or `--start-lib` group's): an object before it
/// that asks for a name extracts the member that defines it under GNU ld's
/// rules as well as LLD's. Told by the relink of its command line
/// (`note_order`), 0 until then. `assigned` are the names that `--defsym` defines.
static FIRST_OTHER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

pub fn note_order(inputs: &[bald_args_common::Input<'_>], assigned: &[Vec<u8>]) {
    let object = |i: &bald_args_common::Input<'_>| {
        !i.lazy && matches!(&i.kind, bald_args_common::InputKind::File(p) if p.ends_with(".o"))
    };
    let first = inputs.iter().position(|i| !object(i)).unwrap_or(inputs.len());
    FIRST_OTHER.store(first, std::sync::atomic::Ordering::Relaxed);
    bald_elf_replace_inputs::ahead::note(inputs, assigned);
    bald_elf_replace_places::note(inputs);
}

/// Whether the object with this key is one that the command line names before every archive.
pub fn ahead(order: &FxHashMap<String, usize>, key: &str) -> bool {
    order.get(key).is_some_and(|&at| at < FIRST_OTHER.load(std::sync::atomic::Ordering::Relaxed))
}

/// The names this link's loose objects ask for strongly, as the cache's
/// name hashes: those of `edited` from what they are now, one's not in
/// `changed` from its record (a patch's, else the cache's).
pub fn still_requested(shelf: &Shelf<'_, '_, '_>, changed: &[Changed<'_>], edited: &[Changed<'_>]) -> FxHashSet<u64> {
    let ahead = |key: &str| ahead(shelf.order, key);
    let keys: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let placed: FxHashMap<&str, &bald_elf_replace_state::Object> =
        (shelf.state.iter().flat_map(|s| &s.objects)).map(|o| (o.key.as_str(), o)).collect();
    let mut asked: FxHashSet<u64> = (shelf.loaded.index.iter())
        .filter_map(|(key, entry)| {
            let key = bald_elf_replace_old::stable(std::str::from_utf8(key).ok().filter(|key| key.ends_with(".o"))?);
            (!keys.contains(key.as_str()) && !placed.contains_key(key.as_str()) && ahead(&key)).then_some(entry)
        })
        .flat_map(|entry| entry.meta().iter().filter(|m| strong_reference(m)).map(|m| m.c))
        .collect();
    let unchanged = placed.values().filter(|o| !keys.contains(o.key.as_str()) && ahead(&o.key));
    let named = unchanged
        .flat_map(|o| crate::strong_requests(o))
        .chain(edited.iter().filter(|c| ahead(&c.key)).flat_map(|c| crate::requests(&c.object)));
    asked.extend(named.map(|name| bald_input_name::name_confirm(shelf.keys, name)));
    asked
}

/// The names of `given_up` that have the link load more members: names of definitions that go and that the image did
/// not have (it left them out, unused), which an object the link loaded, or a changed one, asks strongly for. In a
/// section the link collects too, such a reference extracts a member. `None` where what loads is not sure. (That one
/// has a member that is loaded load sooner is `bald_elf_replace_demand_order`'s to see.)
fn asked_afresh(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    mut given_up: FxHashSet<u64>,
) -> Result<Option<FxHashSet<Vec<u8>>>, String> {
    let confirm = |name: &[u8]| bald_input_name::name_confirm(shelf.keys, name);
    if given_up.is_empty() {
        return Ok(Some(FxHashSet::default()));
    }
    for c in changed {
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            if symbol.binding() != STB_LOCAL && symbol.shndx != u32::from(SHN_UNDEF) {
                given_up.remove(&confirm(c.object.symbol_name(i)));
            }
        }
    }
    if given_up.is_empty() {
        return Ok(Some(FxHashSet::default()));
    }
    let keys: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let placed: FxHashMap<&str, &bald_elf_replace_state::Object> =
        (shelf.state.iter().flat_map(|s| &s.objects)).map(|o| (o.key.as_str(), o)).collect();
    let recorded: Vec<_> = shelf.loaded.index.iter().collect();
    let asks = |m: &&bald_input_types::GsymMeta| strong_reference(m) && given_up.contains(&m.c);
    let current = |key: &[u8]| {
        std::str::from_utf8(key).is_ok_and(|key| {
            let key = bald_elf_replace_old::stable(key);
            !keys.contains(key.as_str()) && !placed.contains_key(key.as_str())
        })
    };
    let mut asked: FxHashSet<u64> = (par.into_iter(recorded))
        .filter(|(key, entry)| entry.meta().iter().any(|m| asks(&m)) && current(key))
        .flat_map_iter(|(_, entry)| entry.meta().iter().filter(asks).map(|m| m.c))
        .collect();
    let unchanged = placed.values().filter(|o| !keys.contains(o.key.as_str())).flat_map(|o| crate::strong_requests(o));
    let named = unchanged.chain(changed.iter().flat_map(|c| crate::requests(&c.object))).map(confirm);
    asked.extend(named.filter(|hash| given_up.contains(hash)));
    if !asked.is_empty() {
        let loose = loose_definitions(shelf, &keys);
        asked.retain(|hash| !loose.contains(hash));
    }
    if asked.is_empty() {
        return Ok(Some(FxHashSet::default()));
    }
    let loads = bald_elf_replace_still_loaded::other::loads(par, shelf, &asked, &selected(par, shelf, changed).0)?;
    // GNU ld loads a member only for what was asked for before it comes to the archive.
    Ok(loads.filter(|names| names.is_empty() || shelf.context.lld()))
}

/// Leave out the names that no object asked strongly for, or does now: no member loaded for them. (Each object defines
/// for itself the `DW.ref` names that it uses.)
fn retain_asked(par: &bald_par::Par, shelf: &Shelf<'_, '_, '_>, changed: &[Changed<'_>], names: &mut FxHashSet<u64>) {
    if names.is_empty() {
        return;
    }
    let confirm = |name: &[u8]| bald_input_name::name_confirm(shelf.keys, name);
    let recorded: Vec<_> = shelf.loaded.index.iter().collect();
    let sought = |m: &&bald_input_types::GsymMeta| names.contains(&m.c) && strong_reference(m);
    let mut asked: FxHashSet<u64> =
        par.iter(&recorded).flat_map_iter(|(_, entry)| entry.meta().iter().filter(sought).map(|m| m.c)).collect();
    let placed = shelf.state.iter().flat_map(|s| &s.objects).flat_map(crate::strong_requests);
    asked.extend(placed.chain(changed.iter().flat_map(|c| crate::requests(&c.object))).map(confirm));
    names.retain(|name| asked.contains(name));
}

/// Body edits keep their existing proof. A name no longer demanded strongly,
/// or newly defined, can remove a member; a new lazy provider can add one.
/// Returns the names for which the link loads members that it did not, though
/// nothing that it keeps may use them.
pub fn transitions<'s>(
    par: &bald_par::Par,
    shelf: &'s Shelf<'_, '_, '_>,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    tables: &std::cell::OnceCell<Tables<'s>>,
) -> Result<FxHashSet<Vec<u8>>, String> {
    if !shelf.context.lld() {
        bald_elf_replace_thin_index::covers(shelf, changed)?;
    }
    let (mut risky, mut given_up) = (FxHashSet::default(), FxHashSet::default());
    // The names that members define newly, or objects behind the first archive: what comes first may be another member's.
    let ahead = |key: &str| ahead(shelf.order, key);
    let mut gained: FxHashSet<&[u8]> = FxHashSet::default();
    // Only the changed objects' records are looked up: naming every
    // record of a large link on one thread took 60 ms.
    let wanted: FxHashSet<&str> = changed.iter().filter(|c| c.old.present.is_none()).map(|c| c.key.as_str()).collect();
    let recorded: Vec<_> = shelf.loaded.index.iter().collect();
    let entries: FxHashMap<String, _> = par
        .into_iter(recorded)
        .filter_map(|(key, entry)| {
            let key = bald_elf_replace_old::stable(std::str::from_utf8(key).ok()?);
            wanted.contains(key.as_str()).then_some((key, entry))
        })
        .collect();
    let (loose, still) = (std::cell::OnceCell::new(), std::cell::OnceCell::new());
    let mut loses = false;
    // The names that a changed object defined and defines no more.
    let hash = |name: &[u8]| bald_input_name::name_confirm(shelf.keys, name);
    let lost = std::cell::LazyCell::new(|| {
        let mut lost: FxHashSet<u64> = FxHashSet::default();
        for c in changed.iter().filter(|c| c.old.present.is_none()) {
            let mut before: FxHashSet<u64> = FxHashSet::default();
            if let Some(old) = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == c.key)) {
                before.extend(old.names.iter().map(|name| &name.name).chain(&old.spare).map(|name| hash(name)));
            } else if let Some(entry) = entries.get(&c.key) {
                before.extend(entry.meta().iter().filter(|m| m.flags & (1 << 20 | 256) != 0).map(|m| m.c));
            }
            let globals = c.object.symbols.iter().enumerate();
            for (i, _) in globals.filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.in_section()) {
                before.remove(&hash(c.object.symbol_name(i)));
            }
            lost.extend(before);
        }
        lost
    });
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        // A new object (a codegen unit or member that came) made no
        // demands before.
        let new = c.old.ranges.is_empty() && c.old.globals.is_empty();
        let placed = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == c.key));
        let entry = entries.get(&c.key);
        if placed.is_none() && entry.is_none() && !new {
            return Err("an archive selection has no previous name record".into());
        }
        let unchanged: FxHashSet<_> = c
            .old
            .globals
            .keys()
            .map(Vec::as_slice)
            .chain(crate::requests(&c.object))
            .map(|name| bald_input_name::name_confirm(shelf.keys, name))
            .collect();
        // What it defines that it did not: a copy of an inline function it
        // had before and has still, though another object's is the image's,
        // is nothing new (a C++ object has thousands, and each one asked
        // for every input's names to be read).
        let had: FxHashSet<u64> = match placed {
            Some(old) => old.spare.iter().map(|name| bald_input_name::name_confirm(shelf.keys, name)).collect(),
            None => (entry.into_iter())
                .flat_map(|entry| entry.meta().iter().filter(|m| m.flags & (1 << 20 | 256) != 0).map(|m| m.c))
                .collect(),
        };
        // How many names it defines that it had, to see whether it lost any without a look at each.
        let mut stay = 0;
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            let name = c.object.symbol_name(i);
            let defined = symbol.binding() != STB_LOCAL && symbol.in_section();
            if defined && c.old.globals.contains_key(name) {
                stay += 1;
            } else if defined {
                let hash = bald_input_name::name_confirm(shelf.keys, name);
                stay += usize::from(had.contains(&hash));
                let behind = !ahead(&c.key);
                if !had.contains(&hash)
                    && (!loose.get_or_init(|| loose_definitions(shelf, &FxHashSet::default())).contains(&hash)
                        || behind && lost.contains(&hash))
                {
                    risky.insert(hash);
                    if behind {
                        gained.insert(name);
                    }
                }
            }
        }
        let had_names = placed.map_or(0, |old| old.names.len()) + had.len();
        loses |= stay < had_names;
        // A member that defines a name no more can have been loaded for it,
        // and whatever defines it no more kept another member out.
        if c.old.was.is_none() || c.key.ends_with(')') {
            let symbols = c.object.symbols.iter().enumerate();
            let defined = symbols.filter(|(_, s)| s.binding() != STB_LOCAL && s.shndx != u32::from(SHN_UNDEF));
            let now: FxHashSet<u64> =
                defined.map(|(i, _)| bald_input_name::name_confirm(shelf.keys, c.object.symbol_name(i))).collect();
            let placed = placed.iter().flat_map(|object| &object.names);
            let before = placed.map(|name| bald_input_name::name_confirm(shelf.keys, &name.name)).chain(had);
            let gone: Vec<u64> = before.filter(|hash| !now.contains(hash)).collect();
            // (One the image has is followed by its name.)
            let held: FxHashSet<u64> = match gone.is_empty() {
                true => FxHashSet::default(),
                false => c.old.globals.keys().map(|n| bald_input_name::name_confirm(shelf.keys, n)).collect(),
            };
            given_up.extend(gone.iter().filter(|hash| !held.contains(hash)));
            if c.key.ends_with(')') {
                risky.extend(gone);
            }
        }
        // What another object still asks for keeps extracting what it did,
        // from an object ahead of every archive as the dropped one was: one
        // on the command line before the first, or a codegen unit rustc
        // stopped making (none follows an archive, `bald_elf_replace_churn`).
        let first = FIRST_OTHER.load(std::sync::atomic::Ordering::Relaxed);
        let ahead = match shelf.order.get(&c.key) {
            Some(&at) => at < first,
            None => c.key.ends_with(".rcgu.o") && !c.key.ends_with(')'),
        };
        let asked = |hash: &u64| ahead && still.get_or_init(|| still_requested(shelf, changed, changed)).contains(hash);
        if let Some(old) = placed {
            risky.extend(
                crate::strong_requests(old)
                    .map(|n| bald_input_name::name_confirm(shelf.keys, n))
                    .filter(|hash| !unchanged.contains(hash) && !asked(hash)),
            );
        } else if let Some(entry) = entry {
            // A group's signature, or a weak definition in a group (an
            // archive member records which), names a definition, not a
            // demand, whether the object still defines it or not.
            let grouped: FxHashSet<u64> = entry.sig().iter().map(|m| m.c).collect();
            // Nor is a definition in a section (bit 20 of a record a
            // patching link's cache keeps), which the link may have
            // collected or folded away.
            let demand = |m: &&bald_input_types::GsymMeta| strong_reference(m) && !grouped.contains(&m.c);
            risky.extend(
                (entry.meta().iter()).filter(demand).filter(|m| !unchanged.contains(&m.c) && !asked(&m.c)).map(|m| m.c),
            );
        }
    }
    let Some(loading) = asked_afresh(par, shelf, changed, given_up)? else {
        return Err("a definition that goes may have kept out an archive member that defines its name too".into());
    };
    retain_asked(par, shelf, changed, &mut risky);
    // Last, as it is most of the time and the others refuse as many edits.
    let asks_as_before = || {
        // A round that lays out more of the unchanged objects asks what the
        // one before did: the names at risk are the changed objects', and an
        // unchanged one is in the tables whether it is laid out again or not.
        // One laid out again whole, for data that moves, is what it was.
        let edited = changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none());
        bald_elf_replace_old::archive_answer::check(
            shelf.loaded.generation,
            &risky,
            edited.map(|c| c.key.as_str()),
            || match bald_elf_replace_still_loaded::all(par, shelf, changed, &risky) {
                true => Ok(()),
                false => shelf.check_archive_demand::<false>(par, &risky, changed, tables),
            },
        )
    };
    let mut wanted = FxHashSet::default();
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        let mut uses = crate::requests(&c.object);
        let Some(first) = uses.next() else { continue };
        // Only a previous strong reference already made the archive demand.
        // Index it once: a body edit can keep thousands of references.
        let placed = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == c.key));
        let mut previous: FxHashSet<&[u8]> =
            placed.into_iter().flat_map(|o| o.undefined.iter().map(Vec::as_slice)).collect();
        for name in placed.into_iter().flat_map(|o| &o.weak_undefined) {
            previous.remove(name.as_slice());
        }
        let recorded: FxHashSet<_> = if placed.is_none() {
            shelf
                .loaded
                .index
                .get(c.key.as_bytes())
                .into_iter()
                .flat_map(|entry| {
                    entry
                        .meta()
                        .iter()
                        .filter(|meta| strong_reference(meta))
                        .map(|meta| (meta.len as usize, meta.h, meta.c))
                })
                .collect()
        } else {
            FxHashSet::default()
        };
        for name in std::iter::once(first).chain(uses) {
            let known = if placed.is_some() {
                previous.contains(name)
            } else {
                recorded.contains(&(
                    name.len(),
                    bald_input_name::name_bytes_hash(name),
                    bald_input_name::name_confirm(shelf.keys, name),
                ))
            };
            if !known {
                wanted.insert(name.to_vec());
            }
        }
    }
    // What asks for a name that another object has lost takes the first member that defines it now, too. (A copy beside
    // the ones there were has nothing more load.)
    wanted.extend(gained.into_iter().filter(|name| lost.contains(&hash(name))).map(<[u8]>::to_vec));
    if loses {
        let mut lost = lost.clone();
        let loading: FxHashSet<u64> = loading.iter().map(|name| hash(name)).collect();
        lost.retain(|name| !loading.contains(name));
        if !lost.is_empty() && bald_elf_replace_still_loaded::next::defines(par, image, shelf, changed, &lost)? {
            return Err("a name that goes is still asked for, and an unselected archive member defines it".into());
        }
    }
    if wanted.is_empty() {
        asks_as_before()?;
        return Ok(loading);
    }
    let names = &wanted;
    // A weak definition the image has stands while nothing else a link
    // could load defines the name: a reference that comes before it in
    // the link would have a full link take a member that does from an
    // archive between them, and bind to that one.
    let globals = image.globals(par, &names.iter().map(Vec::as_slice).collect());
    let weak: FxHashSet<&[u8]> = (globals.iter())
        .filter(|(_, symbol)| symbol.is_some_and(|symbol| symbol.binding() == STB_WEAK))
        .map(|(name, _)| name.as_slice())
        .collect();
    if !weak.is_empty() && unselected_defines(par, shelf, changed, &weak)? {
        return Err("a new strong reference to a weak definition needs command-line resolution".into());
    }
    // So does any definition of an object the link loaded, whether the image
    // has it or not: where a member the link left out defines the name too,
    // in an archive the link comes to before the one it took (or first, as
    // LLD takes it), a reference from an object ahead of both has a full link
    // take that member.
    let names: FxHashSet<&[u8]> = names.iter().map(Vec::as_slice).filter(|name| !weak.contains(name)).collect();
    let lld = shelf.context.lld();
    let mut held: FxHashSet<&[u8]> = names.iter().copied().filter(|&name| globals.contains_key(name)).collect();
    if !lld {
        // Telling this costs a look through every object's record.
        let absent = names.iter().copied().filter(|name| !held.contains(name)).collect();
        held.extend(loaded_definitions(par, shelf, changed, &absent).into_keys());
        // A library's definition stands only while nothing asks for the name ahead of an archive before the library.
        let imported = image.import_names(par);
        held.extend(names.iter().filter(|name| imported.contains(*name)));
    }
    // LLD takes every name from the first archive that has it, whoever
    // asks and when, so only that member counts, unless the image has the
    // name from an object's common, which keeps no member out. (A Rust
    // program's libraries hold other copies of what its generic code
    // instantiates.)
    let zeroed = |name: &&[u8]| {
        let section = |symbol: bald_elf_replace_elf::Symbol| image.elf.sections.get(symbol.shndx as usize);
        let of = globals.get(*name).copied().flatten().and_then(section);
        of.is_some_and(|section| section.kind == bald_elf_types::SHT_NOBITS)
    };
    let anywhere: FxHashSet<&[u8]> = held.iter().copied().filter(|name| !lld || zeroed(name)).collect();
    let unselected = !anywhere.is_empty() && unselected_defines(par, shelf, changed, &anywhere)?
        || lld && first_unselected(par, shelf, changed, (&names, &held))?;
    if unselected {
        return Err(
            "a new reference to a name an unselected archive member defines too needs command-line resolution".into()
        );
    }
    if shelf.others.lazy_defines(par, &|name| wanted.contains(name))? {
        return Err("a new reference has an unloaded provider that needs command-line resolution".into());
    }
    asks_as_before()?;
    Ok(loading)
}

/// The members the link selected or a patch has placed since, by their stable keys, and its regular archives.
pub fn selected<'s>(
    par: &bald_par::Par,
    shelf: &'s Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
) -> (FxHashSet<String>, Vec<&'s str>) {
    let recorded: Vec<_> = shelf.loaded.index.iter().collect();
    let member = |(key, _): &(&&[u8], _)| {
        std::str::from_utf8(key).ok().filter(|key| key.ends_with(')')).map(bald_elf_replace_old::stable)
    };
    let mut selected: FxHashSet<String> = par.iter(&recorded).filter_map(member).collect();
    selected.extend(shelf.state.iter().flat_map(|state| &state.objects).map(|object| object.key.clone()));
    selected.extend(changed.iter().map(|c| c.key.clone()));
    let archives = recorded.iter().filter(|(_, entry)| entry.nsyms == 0 && entry.patch().starts_with(b"BELFAR"));
    (selected, archives.filter_map(|(key, _)| std::str::from_utf8(key).ok()).collect())
}

/// Whether a member of one of the link's regular archives that it did not
/// select, and no patch has placed since, defines one of `names`, or may.
fn unselected_defines(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    names: &FxHashSet<&[u8]>,
) -> Result<bool, String> {
    let (selected, archives) = selected(par, shelf, changed);
    unselected_member(par, shelf, (&archives, &selected), names)
}

/// As `unselected_defines`, of the archives at `paths`. All their members are read at once: Zed links 1,095 archives,
/// most of a few members, and one archive after another used few of the cores.
fn unselected_member(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    (paths, selected): (&[&str], &FxHashSet<String>),
    names: &FxHashSet<&[u8]>,
) -> Result<bool, String> {
    let mapped: Vec<_> = paths.iter().map(|&path| (path, shelf.others.mapped(shelf.others.now(path)).1)).collect();
    let listed: Result<Vec<_>, String> = (par.iter(&mapped))
        .map(|&(path, data)| {
            let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
            let members = bald_elf_archive_patch::regular_members(data).ok_or("an archive is malformed")?;
            Ok(members.into_iter().map(|(name, member)| (path, name, member)).collect())
        })
        .collect();
    let members: Vec<(&str, &str, &[u8])> = listed?.into_iter().flat_map(|members: Vec<_>| members).collect();
    let sought = Sought::new(names.iter().copied());
    let defines = |par: &bald_par::Par, &(path, name, member): &(&str, &str, &[u8])| {
        if selected.contains(&bald_elf_replace_old::stable(&format!("{path}({name})"))) {
            return false;
        }
        // Bitcode, or an object that cannot be read, may define it.
        let Some(elf) = bald_elf_replace_elf::Elf::parse(member) else {
            return [&b"\x7fELF"[..], b"BC\xc0\xde", b"\xde\xc0\x17\x0b"].iter().any(|magic| member.starts_with(magic));
        };
        let Some(table) = elf.sections.iter().position(|section| section.kind == bald_elf_types::SHT_SYMTAB) else {
            return false;
        };
        let strings = elf.bytes(elf.sections[table].link as usize);
        let rows = elf.bytes(table).unwrap_or_default();
        // A name that cannot be read may be one of them.
        let defined = |(i, symbol): (usize, bald_elf_replace_elf::Symbol)| {
            prefetch_name(rows, strings.unwrap_or_default(), i);
            symbol.binding() != STB_LOCAL
                && symbol.shndx != u32::from(SHN_UNDEF)
                && strings.is_none_or(|strings| sought.find(strings, symbol.name) != Ok(None))
        };
        elf.symbols(par, table).is_none_or(|symbols| symbols.into_iter().enumerate().any(defined))
    };
    Ok(par.iter(&members).map_par(defines).any(|defines| defines))
}

/// Which of `names` the objects of the link define, each with the place of the first such object that the command line
/// names, if one does.
fn loaded_definitions<'n>(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    names: &FxHashSet<&'n [u8]>,
) -> FxHashMap<&'n [u8], Option<usize>> {
    let mut loaded: FxHashMap<&'n [u8], Option<usize>> = FxHashMap::default();
    if names.is_empty() {
        return loaded;
    }
    let mut found = |name: &[u8], at: Option<usize>| {
        if let Some(&name) = names.get(name) {
            let first = loaded.entry(name).or_default();
            *first = first.iter().copied().chain(at).min();
        }
    };
    for c in changed {
        let at = shelf.order.get(&c.key).copied();
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            if symbol.binding() != STB_LOCAL && symbol.in_section() {
                found(c.object.symbol_name(i), at);
            }
        }
    }
    let mut placed: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        if placed.insert(&object.key) {
            let at = shelf.order.get(&object.key).copied();
            object.names.iter().map(|name| &name.name).chain(&object.spare).for_each(|name| found(name, at));
        }
    }
    let hashed: FxHashMap<u64, &[u8]> =
        names.iter().map(|name| (bald_input_name::name_confirm(shelf.keys, name), *name)).collect();
    let entries: Vec<_> = shelf.loaded.index.iter().collect();
    let recorded: Vec<(&[u8], Option<usize>)> = (par.into_iter(entries))
        .flat_map_iter(|(key, entry)| {
            let defined = entry.meta().iter().filter(|m| m.flags & 1 << 20 != 0).filter_map(|m| hashed.get(&m.c));
            let place = std::cell::LazyCell::new(|| {
                let key = bald_elf_replace_old::stable(std::str::from_utf8(key).ok()?);
                (!placed.contains(key.as_str())).then(|| shelf.order.get(&key).copied())
            });
            defined.filter_map(move |&name| Some((name, (*place)?)))
        })
        .collect();
    recorded.into_iter().for_each(|(name, at)| found(name, at));
    loaded
}

/// Whether the first archive member that defines one of `names`, which an
/// object of the link defines (surely those `held`), is one that the link did
/// not select. LLD loads it as soon as anything asks for the name, unless
/// something loaded before defines it. The link can have the name from a later
/// member, which it loaded for another name.
fn first_unselected(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    (names, held): (&FxHashSet<&[u8]>, &FxHashSet<&[u8]>),
) -> Result<bool, String> {
    if names.is_empty() {
        return Ok(false);
    }
    // Asked of only where a member that is not selected comes first.
    let loaded = std::cell::LazyCell::new(|| loaded_definitions(par, shelf, changed, names));
    // Whether an object that the command line names from `at` on, or none, is the first to define it.
    let open = |name: &[u8], at: usize| match loaded.get(name) {
        Some(first) => first.is_none_or(|direct| direct >= at),
        None => held.contains(name),
    };
    let (selected, archives) = selected(par, shelf, changed);
    let scripts = bald_elf_replace_places::Scripts::read(par, shelf)?;
    let mut archives: Vec<(usize, &str)> =
        archives.into_iter().map(|path| (scripts.earliest(shelf, path), path)).collect();
    archives.sort_unstable();
    let mut pending = names.clone();
    // An archive can have a million symbols: a bit for the length and last byte rules most of them out.
    let bit = |name: &[u8]| 1u64 << ((name.len() + 7 * usize::from(name.last().copied().unwrap_or(0))) % 64);
    let bits = names.iter().fold(0, |bits, name| bits | bit(name));
    // What each archive's table says of them, in its order, read on every core: Zed links 1,095 archives.
    let mapped: Vec<_> =
        archives.into_iter().map(|(at, path)| (at, path, shelf.others.mapped(shelf.others.now(path)).1)).collect();
    let named = |&(name, _): &(&[u8], usize)| bits & bit(name) != 0 && names.contains(name);
    let listed: Vec<_> = (par.iter(&mapped))
        .map(|&(.., data)| Some(bald_ar::gnu_symbols(data?)?.filter(named).collect::<Vec<_>>()))
        .collect();
    for ((at, path, data), symbols) in mapped.into_iter().zip(listed) {
        if pending.is_empty() {
            break;
        }
        let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
        let Some(symbols) = symbols else {
            pending.retain(|name| open(name, at));
            if unselected_member(par, shelf, (&[path], &selected), &pending)? {
                return Ok(true);
            }
            continue;
        };
        let members = std::cell::LazyCell::new(|| bald_elf_archive_patch::regular_members(data));
        // (Another archive can be ahead of one that a script names. The first member of this one counts.)
        let certain = scripts.certain(shelf, path);
        let mut seen: FxHashSet<&[u8]> = FxHashSet::default();
        for (name, header) in symbols {
            if !pending.contains(name) || !seen.insert(name) {
                continue;
            }
            if certain {
                pending.remove(name);
            }
            // (A member's bytes follow its header.)
            let body = data.as_ptr() as usize + header + 60;
            let members = members.as_ref().ok_or("an archive is malformed")?;
            let member = members.iter().find(|(_, member)| member.as_ptr() as usize == body);
            let taken = |(member, _): &(&str, _)| {
                selected.contains(&bald_elf_replace_old::stable(&format!("{path}({member})")))
            };
            if !member.is_some_and(taken) && open(name, at) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// A cached reference that can pull in an archive member or keep a shared library.
#[inline]
pub fn strong_reference(meta: &bald_input_types::GsymMeta) -> bool {
    use bald_input_types::GsymMeta;
    meta.flags
        & (GsymMeta::GROUPED_DEFINITION
            | GsymMeta::REPLACE_FULL_LINK
            | GsymMeta::PLUGIN_IR_DEFINITION
            | 1 << 19
            | 1 << 20)
        == 0
}
