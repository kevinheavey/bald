//! Which object's copy of a COMDAT group the link keeps.
//!
//! A link keeps the copy of the first input that has the group. Neither the
//! image nor the cache's record of a losing copy says whose copy that was,
//! so a changed object's copy of a function the image has from an unchanged
//! one could be either's. It is the unchanged one's wherever that comes
//! first, and nothing moves: the callers, one in every object of a C++
//! program for `std::vector`'s functions, stay as they are. Where the
//! changed object comes first now, the object whose copy the image has is
//! laid out again without it, and the name keeps its address.
mod nameless;
mod plain;
use bald_elf_replace::Changed;
use bald_elf_replace_copies::Told;
use bald_elf_replace_elf::Symbol;
use bald_elf_replace_first_copy::{any_before, first};
use bald_elf_replace_image::Image;
use bald_elf_replace_input_order::Order;
use bald_elf_replace_inputs::{Held, Shelf};
use bald_elf_replace_object::Object;
use bald_elf_replace_old::stable;
use bald_elf_replace_same_copies as same;
use bald_elf_replace_spans::Spans;
use bald_elf_types::{SHT_FINI_ARRAY, SHT_INIT_ARRAY, STB_GNU_UNIQUE, STB_LOCAL, STB_WEAK};
use bald_input_cache_format::EntryView;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A name as the cache keeps it: its length and two hashes.
type Key = (u32, u64, u64);

/// Why a link in full has to tell whose copy of a name wins.
fn untold(name: &[u8]) -> String {
    format!("the order of the objects that have {} is not told", String::from_utf8_lossy(name))
}

/// Whether the image's definition is a copy that input order chose, as far
/// as its symbol tells: a hidden one, which a link makes local, may be.
fn copy(symbol: &Symbol) -> bool {
    symbol.in_section() && matches!(symbol.binding(), STB_WEAK | STB_GNU_UNIQUE | STB_LOCAL)
}

/// Whether it is an object that the edit changed.
fn edited(c: &Changed<'_>) -> bool {
    c.old.present.is_none() && c.old.was.is_none()
}

/// A changed object's group whose copy the image has from an unchanged one.
struct Open {
    k: usize,
    signature: Vec<u8>,
    names: Vec<Vec<u8>>,
    /// Where the image has the first of the names.
    at: u64,
}

/// Tell each changed object which of its COMDAT copies lose to an unchanged
/// object's (`Old::beaten`), and add the unchanged objects whose copies now
/// lose to a changed one's. Returns whether it added any. A copy it can say
/// nothing of is left out: the plan then moves the name with its users.
/// `collects` says that the link leaves out unused sections, so that the
/// image may lack the copy of the first object that has the group.
pub fn settle<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &'a Shelf<'_, '_, '_>,
    changed: &mut Vec<Changed<'a>>,
    collects: bool,
) -> Result<bool, String> {
    let asked: Vec<usize> = (0..changed.len())
        .filter(|&k| {
            let old = &changed[k].old;
            old.present.is_none() && old.was.is_none() && old.beaten.is_none()
        })
        .collect();
    let unchanged = |c: &Changed<'_>| c.old.present.is_some() || c.old.was.is_some();
    if collects && (!asked.is_empty() || changed.iter().any(unchanged)) {
        plain::settle(par, image, shelf, changed)?;
    }
    if asked.is_empty() {
        return Ok(false);
    }
    let order = Order::new(par, shelf);
    unmasked(&order, changed, &asked)?;
    handed_over(&order, changed)?;
    let added = overtaken(image, (shelf, &order), changed, &asked, collects)?;
    // Each object's groups whose copy the image has from an unchanged object.
    let mut open: Vec<Open> = Vec::new();
    // Those that it has from one that is laid out again for another reason.
    let mut added_too: Vec<Open> = Vec::new();
    {
        let spans = |of: &dyn Fn(&Changed<'_>) -> bool| {
            let ranges = changed.iter().filter(|c| of(c)).flat_map(|c| &c.old.ranges);
            Spans::new(ranges.map(|&(start, size, _)| (start, size)))
        };
        let (here, unchanged) = (spans(&|_| true), spans(&|c| !edited(c)));
        for &k in &asked {
            let c = &changed[k];
            let told = Told::of(&c.object);
            let names = told.iter().flat_map(|told| &told.0).map(|(name, ..)| *name).collect();
            let globals = image.globals(par, &names);
            let other =
                |name: &[u8]| globals.get(name).copied().flatten().filter(|s| copy(s) && !here.contains(s.value));
            let there =
                |name: &[u8]| globals.get(name).copied().flatten().filter(|s| copy(s) && unchanged.contains(s.value));
            for (group, told) in c.object.groups.iter().zip(&told).filter(|(_, told)| !told.held(&c.old.globals)) {
                let elsewhere = told.elsewhere(other).map(|symbol| (symbol, &mut open));
                let elsewhere = elsewhere.or_else(|| Some((told.elsewhere(there)?, &mut added_too)));
                if let Some((symbol, groups)) = elsewhere {
                    let names = told.0.iter().map(|(name, ..)| name.to_vec()).collect();
                    groups.push(Open { k, signature: group.signature.to_vec(), names, at: symbol.value });
                }
            }
        }
    }
    for &k in &asked {
        let old = &mut changed[k].old;
        (old.beaten, old.ahead, old.behind) = (Some(FxHashSet::default()), Vec::new(), Vec::new());
    }
    nameless::settle(&order, changed, &asked)?;
    // The unchanged objects with a copy ahead of the image's of each name. They stand for it.
    let mut stood_for: FxHashMap<&[u8], Vec<&str>> = FxHashMap::default();
    if !(open.is_empty() && added_too.is_empty()) {
        for object in shelf.state.iter().flat_map(|state| &state.objects).filter(|object| !object.ahead.is_empty()) {
            if !changed.iter().any(|c| c.key == object.key && edited(c)) {
                object.ahead.iter().for_each(|name| stood_for.entry(name).or_default().push(&object.key));
            }
        }
    }
    let stands = |group: &Open, changed: &[Changed<'_>]| {
        let ahead = stood_for.get(group.names[0].as_slice()).map_or(&[][..], Vec::as_slice);
        let before = any_before(ahead.len(), |i| order.before(ahead[i], &changed[group.k].key));
        before.map_err(|_| untold(&group.names[0]))
    };
    for group in added_too {
        if stands(&group, changed)? {
            beat(changed, group, None);
        }
    }
    // A copy that lost before lost to an earlier object's, and another
    // object takes a group over only by coming before the one that had it,
    // or as the first of those left. (Of a link that collects sections, the
    // image may lack the first copy.)
    if !collects {
        let mut lost: FxHashMap<usize, Lost<'_>> = FxHashMap::default();
        open.retain(|group| {
            let lost = lost.entry(group.k).or_insert_with(|| Lost::of(par, shelf, &changed[group.k].key));
            let known = group.names.iter().all(|name| lost.holds(shelf, name));
            if known && let Some(beaten) = &mut changed[group.k].old.beaten {
                beaten.insert(group.signature.clone());
            }
            !known
        });
    }
    if open.is_empty() {
        return Ok(added);
    }
    let names: Vec<(&[u8], u64)> = open.iter().map(|group| (group.names[0].as_slice(), group.at)).collect();
    let keys: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let owners = owners(par, image, shelf, &names, &keys, collects);
    // The owners that come after, each with the groups it would give up.
    let mut later: Vec<(String, Vec<Open>)> = Vec::new();
    for (group, owner) in open.into_iter().zip(owners) {
        if stands(&group, changed)? {
            beat(changed, group, None);
            continue;
        }
        let Some(owner) = owner else { continue };
        match order.before(&stable(&owner), &changed[group.k].key) {
            Some(true) => beat(changed, group, None),
            Some(false) => match later.iter_mut().find(|(key, _)| *key == owner) {
                Some((_, groups)) => groups.push(group),
                None => later.push((owner, vec![group])),
            },
            None => {}
        }
    }
    let mut read = Vec::with_capacity(later.len());
    for (key, groups) in later {
        let data = bald_elf_replace_drops::object(shelf, &key)
            .ok_or("an object that holds a copy the edit replaces is unreadable")?;
        // Most often every object's copy is the same: the image's serves.
        let owner = Object::parse_in(par, data, &shelf.copies)?;
        let (there, initializing) = (same::Copies::of(&owner), initializing(&owner));
        let mut here = FxHashMap::default();
        let differ: FxHashSet<Vec<u8>> = (groups.iter())
            .filter(|group| {
                let here = here.entry(group.k).or_insert_with(|| same::Copies::of(&changed[group.k].object));
                initializing.contains(group.signature.as_slice()) || !same::copy(par, here, &there, &group.signature)
            })
            .map(|group| group.signature.clone())
            .collect();
        for group in groups {
            if !differ.contains(&group.signature) {
                beat(changed, group, Some(&key));
            }
        }
        if !differ.is_empty() {
            read.push((key, data));
        }
    }
    let bytes = read.iter().map(|&(_, data)| data);
    bald_elf_replace_moves::sooner_bytes((image, shelf.loaded), "a first copy", (bytes, changed))?;
    for (key, data) in &read {
        bald_elf_replace_moves::adopt(par, shelf.loaded, image, shelf.state, changed, key, data, &shelf.copies)?;
    }
    Ok(added || !read.is_empty())
}

/// Fail if an edit takes away a copy that came before the image's
/// (`Old::ahead`) while another object has one that lost to it alone: that
/// may come before the image's too, and differ from it.
fn unmasked(order: &Order<'_, '_, '_, '_>, changed: &[Changed<'_>], asked: &[usize]) -> Result<(), String> {
    let Some(state) = order.shelf.state else { return Ok(()) };
    for c in asked.iter().map(|&k| &changed[k]).filter(|c| !c.old.ahead.is_empty()) {
        let told = Told::of(&c.object);
        let has: FxHashSet<&[u8]> = told.iter().flat_map(|told| &told.0).map(|(name, ..)| *name).collect();
        let gone: FxHashSet<&[u8]> = c.old.ahead.iter().map(Vec::as_slice).filter(|name| !has.contains(name)).collect();
        if gone.is_empty() {
            continue;
        }
        // Those that lost in another object that may come first.
        let mut next: FxHashSet<&[u8]> = FxHashSet::default();
        for object in state.objects.iter().filter(|object| object.key != c.key) {
            let lost = lost(object).filter(|name| gone.contains(name));
            let mut lost = lost.peekable();
            let mut behind = c.old.behind.iter().filter_map(|key| std::str::from_utf8(key).ok());
            if lost.peek().is_some() && behind.any(|key| order.before(&object.key, key) != Some(false)) {
                next.extend(lost);
            }
        }
        if let Some(name) = c.old.ahead.iter().find(|name| next.contains(name.as_slice())) {
            let name = String::from_utf8_lossy(name);
            return Err(format!("{name} goes from the first object that had it, and another may be next"));
        }
    }
    Ok(())
}

/// The names of `object`'s copies that lost to the image's, but for those
/// that come before it.
fn lost(object: &bald_elf_replace_state::Object) -> impl Iterator<Item = &[u8]> {
    let ahead: FxHashSet<&[u8]> = object.ahead.iter().map(Vec::as_slice).collect();
    object.spare.iter().map(Vec::as_slice).filter(move |name| !ahead.contains(name))
}

/// Fail if the object whose copy the image has for an earlier one's
/// (`Old::ahead`) is laid out again along with another that has the group
/// too, also if a later round added that: of the two the first would get the
/// name, although the earlier one's copy is the link's, and that object's
/// record would not say whom it stands before.
fn handed_over(order: &Order<'_, '_, '_, '_>, changed: &[Changed<'_>]) -> Result<(), String> {
    let whole = || changed.iter().filter(|c| c.old.present.is_none());
    let edited = |key: &[u8]| whole().find(|c| c.key.as_bytes() == key);
    let placed = order.shelf.state.iter().flat_map(|state| &state.objects);
    for object in placed.filter(|object| !object.ahead.is_empty()) {
        let holders: Vec<&Changed<'_>> = object.behind.iter().filter_map(|key| edited(key)).collect();
        if holders.is_empty() || edited(object.key.as_bytes()).is_some() {
            continue;
        }
        let ahead: FxHashSet<&[u8]> = object.ahead.iter().map(Vec::as_slice).collect();
        let stands = |name: &[u8]| ahead.contains(name) && holders.iter().any(|c| c.old.globals.contains_key(name));
        for c in whole() {
            let told = Told::of(&c.object);
            let names = told.iter().flat_map(|told| &told.0).map(|(name, ..)| *name);
            let mut names = names.filter(|&name| !c.old.globals.contains_key(name) && stands(name));
            if let Some(name) = names.next()
                && order.before(&object.key, &c.key) != Some(false)
            {
                let name = String::from_utf8_lossy(name);
                return Err(format!("{name} would go to an object after the first that has it"));
            }
        }
    }
    Ok(())
}

/// Give the groups that changed objects `asked` have, and no unchanged one
/// has in the image, to the unchanged object that comes first with a copy,
/// unless that is the same: one the image kept a later copy for
/// (`Old::ahead`), or of a link that collects sections, one whose copy
/// nothing used. Returns whether any object was given one.
fn overtaken<'a>(
    image: &Image<'_>,
    (shelf, order): (&'a Shelf<'_, '_, '_>, &Order<'_, '_, '_, '_>),
    changed: &mut Vec<Changed<'a>>,
    asked: &[usize],
    collects: bool,
) -> Result<bool, String> {
    let par = order.par;
    let mut own: Vec<(usize, Vec<u8>, Vec<u8>)> = Vec::new();
    for &k in asked {
        let c = &changed[k];
        if !collects && !shelf.state.is_some_and(|state| bald_elf_replace_old::behind(state, &c.key)) {
            continue;
        }
        let told = Told::of(&c.object);
        let names = told.iter().filter_map(|told| told.0.first()).map(|(name, ..)| *name).collect();
        let globals = image.globals(par, &names);
        for (group, told) in c.object.groups.iter().zip(&told) {
            let Some(&(name, ..)) = told.0.first() else { continue };
            if told.held(&c.old.globals) || collects && !globals.contains_key(name) {
                own.push((k, group.signature.to_vec(), name.to_vec()));
            }
        }
    }
    if own.is_empty() {
        return Ok(false);
    }
    let edited: FxHashSet<&str> = asked.iter().map(|&k| changed[k].key.as_str()).collect();
    let names: FxHashSet<&[u8]> = own.iter().map(|(.., name)| name.as_slice()).collect();
    // Which unchanged objects have a copy to compare with: as the patches
    // recorded those they laid out, and of the rest as the link did.
    let mut having: FxHashMap<&[u8], Vec<String>> = FxHashMap::default();
    let mut laid_out: FxHashSet<&str> = FxHashSet::default();
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        let whole = object.present.is_none();
        let defined = object.names.iter().map(|name| &name.name).chain(&object.spare).filter(|_| whole && collects);
        let ahead = object.ahead.iter().filter(|_| !collects);
        laid_out.extend(whole.then_some(object.key.as_str()));
        for name in defined.chain(ahead).filter_map(|name| names.get(name.as_slice())) {
            having.entry(name).or_default().push(object.key.clone());
        }
    }
    for (name, definers) in if collects { definers(par, shelf, &names) } else { Vec::new() } {
        let recorded = definers.iter().map(|definer| stable(&String::from_utf8_lossy(definer.1)));
        let recorded = recorded.filter(|key| !laid_out.contains(key.as_str()) && !edited.contains(key.as_str()));
        having.entry(name).or_default().extend(recorded.take(1));
    }
    // The first copies to compare with, by the object that has them: each is read once.
    let mut firsts: Vec<(&String, Vec<usize>)> = Vec::new();
    let mut place: FxHashMap<&String, usize> = FxHashMap::default();
    for (n, (k, _, name)) in own.iter().enumerate() {
        let having = having.get(name.as_slice()).into_iter().flatten();
        let having: Vec<&String> = having.filter(|key| !edited.contains(key.as_str())).collect();
        let of = first(having.len(), |a, b| order.before(having[a], having[b])).map_err(|_| untold(name))?;
        let Some(&first) = having.get(of) else { continue };
        if !order.before(first, &changed[*k].key).ok_or_else(|| untold(name))? {
            continue;
        }
        let at = *place.entry(first).or_insert_with(|| {
            firsts.push((first, Vec::new()));
            firsts.len() - 1
        });
        firsts[at].1.push(n);
    }
    let mut taken: Vec<(usize, String)> = Vec::new();
    let mut here = FxHashMap::default();
    for (first, groups) in firsts {
        let there = bald_elf_replace_drops::object(shelf, first).ok_or("an object with a first copy is unreadable")?;
        let object = Object::parse_in(par, there, &shelf.copies)?;
        let (there, initializing) = (same::Copies::of(&object), initializing(&object));
        for n in groups {
            let (k, signature, _) = &own[n];
            let here = here.entry(*k).or_insert_with(|| same::Copies::of(&changed[*k].object));
            if initializing.contains(signature.as_slice()) || !same::copy(par, here, &there, signature) {
                taken.push((n, first.clone()));
            }
        }
    }
    taken.sort_unstable_by_key(|&(n, _)| n);
    let mut added = false;
    for (n, key) in taken {
        let signature = own[n].1.clone();
        if let Some(c) = changed.iter_mut().find(|c| c.key == key) {
            added |= c.old.takes.insert(signature);
            continue;
        }
        let data = bald_elf_replace_drops::object(shelf, &key).ok_or("an object with a first copy is unreadable")?;
        let bytes = std::iter::once(data);
        bald_elf_replace_moves::sooner_bytes((image, shelf.loaded), "a first copy", (bytes, changed))?;
        // Only the copy is added: what the image has of the object stays.
        let object = Object::parse_in(par, data, &shelf.copies)?;
        let mut old = match shelf.state.and_then(|state| bald_elf_replace_old::from_state(state, &key)) {
            Some(old) => old,
            None => bald_elf_replace_old::from_cache(par, shelf.loaded, image, shelf.state, &key, Some(&object), data)?,
        };
        old.takes.insert(signature);
        changed.push(Changed { hash: bald_input_fingerprint::probe_hash(data), key, object, old });
        added = true;
    }
    Ok(added)
}

/// The groups of `object` that have an initializer: that of an inline variable, or of a template's, which
/// clang puts there. One runs in the place of the object whose copy the link keeps, so no equal copy stands for it.
fn initializing<'a>(object: &Object<'a>) -> FxHashSet<&'a [u8]> {
    let array = |&i: &usize| {
        let kind = object.elf.sections.get(i).map(|section| section.kind);
        matches!(kind, Some(SHT_INIT_ARRAY | SHT_FINI_ARRAY))
            || [&b".ctors"[..], b".dtors"].iter().any(|name| object.section_name(i).starts_with(name))
    };
    let groups = object.groups.iter().filter(|group| group.comdat && group.members.iter().any(array));
    groups.map(|group| group.signature).collect()
}

/// Note that the image's copy of `group` stands for its object's own, which
/// is ahead of that in the link's order if the copy is of an object `behind`.
fn beat(changed: &mut [Changed<'_>], group: Open, behind: Option<&str>) {
    let old = &mut changed[group.k].old;
    if let Some(behind) = behind.map(|key| stable(key).into_bytes()) {
        old.ahead.extend(group.names);
        if !old.behind.contains(&behind) {
            old.behind.push(behind);
        }
    }
    if let Some(beaten) = &mut old.beaten {
        beaten.insert(group.signature);
    }
}

/// The names an object defined whose copies were another object's in the
/// image: as a patch recorded them, or among all those the full link did.
enum Lost<'s> {
    Placed(FxHashSet<&'s [u8]>),
    Recorded(FxHashSet<Key>),
}
impl<'s> Lost<'s> {
    fn of(par: &bald_par::Par, shelf: &Shelf<'s, '_, '_>, key: &str) -> Self {
        if let Some(object) = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == key)) {
            return Lost::Placed(lost(object).collect());
        }
        let entry = bald_elf_replace_old::recorded(par, shelf.loaded, key);
        Lost::Recorded(entry.into_iter().flat_map(|entry| entry.meta().iter()).filter(defines).map(key_of).collect())
    }
    fn holds(&self, shelf: &Shelf<'_, '_, '_>, name: &[u8]) -> bool {
        match self {
            Lost::Placed(names) => names.contains(name),
            Lost::Recorded(names) => names.contains(&bald_input_name::name_key(shelf.keys, name)),
        }
    }
}
fn defines(meta: &&GsymMeta) -> bool {
    meta.flags & 1 << 20 != 0
}
fn key_of(meta: &GsymMeta) -> Key {
    (meta.len, meta.h, meta.c)
}

/// The object whose copy the image has at each name's address, as the cache
/// or the state has its key, where the records tell. Objects with `keys`
/// hold none of them.
fn owners(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    names: &[(&[u8], u64)],
    keys: &FxHashSet<&str>,
    collects: bool,
) -> Vec<Option<String>> {
    let mut owners: Vec<Option<String>> = vec![None; names.len()];
    let mut wanted: FxHashMap<&[u8], Vec<usize>> = FxHashMap::default();
    for (n, &(name, _)) in names.iter().enumerate() {
        wanted.entry(name).or_default().push(n);
    }
    // One a patch laid out records what the image has of it.
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        for name in &object.names {
            for &n in wanted.get(name.name.as_slice()).into_iter().flatten() {
                owners[n] = Some(object.key.clone());
            }
        }
    }
    wanted.retain(|_, all| all.iter().any(|&n| owners[n].is_none()));
    if wanted.is_empty() {
        return owners;
    }
    // Any other is where the full link left it: with the first of those
    // that had the group then, or if that was collected, whose it is there.
    let placed: FxHashSet<&str> =
        shelf.state.iter().flat_map(|state| &state.objects).map(|object| object.key.as_str()).collect();
    // What each object's record says of where its sections are, read once.
    let mut placed_at: FxHashMap<&[u8], Spans> = FxHashMap::default();
    for (name, order) in definers(par, shelf, &wanted.keys().copied().collect()) {
        for &n in &wanted[name] {
            let first = if collects {
                let offset = image.elf.offset_of(names[n].1);
                order.iter().find(|&&(_, key, entry)| {
                    let spans = placed_at.entry(key).or_insert_with(|| {
                        let blob = bald_input_cache_fingerprint::decode_patch_blob(entry.patch());
                        Spans::new(blob.iter().flat_map(|blob| blob.jobs.values()).map(|&(at, size)| (at, size.max(1))))
                    });
                    offset.is_some_and(|at| spans.contains(at))
                })
            } else {
                order.first()
            };
            // One laid out since has no such name in the image.
            owners[n] = first
                .map(|&(_, key, _)| String::from_utf8_lossy(key).into_owned())
                .filter(|key| !placed.contains(stable(key).as_str()) && !keys.contains(stable(key).as_str()));
        }
    }
    owners
}

/// Each object the full link recorded to define a name: its place in the
/// link's order, key and record.
type Definer<'s> = (u64, &'s [u8], &'s EntryView<'s>);

/// Those of each of `names`, first in the link's order first. A name one of
/// whose places is not known is left out.
fn definers<'n, 's>(
    par: &bald_par::Par,
    shelf: &'s Shelf<'_, '_, '_>,
    names: &FxHashSet<&'n [u8]>,
) -> Vec<(&'n [u8], Vec<Definer<'s>>)> {
    let hashed: FxHashMap<Key, &[u8]> =
        names.iter().map(|name| (bald_input_name::name_key(shelf.keys, name), *name)).collect();
    let entries: Vec<_> = shelf.loaded.index.iter().collect();
    let mut found: Vec<(&[u8], &[u8], &EntryView<'_>)> = (par.into_iter(entries))
        .flat_map_iter(|(&key, entry)| {
            let named = entry.meta().iter().filter(defines).filter_map(|meta| hashed.get(&key_of(meta)));
            named.map(move |&name| (name, key, entry))
        })
        .collect();
    found.sort_unstable_by_key(|&(name, key, _)| (name, key));
    let command = |key: &[u8]| shelf.order.get(&stable(&String::from_utf8_lossy(key))).map(|&at| at as u64);
    let direct = |of_name: &[(_, &[u8], _)]| of_name.iter().all(|(_, key, _)| command(key).is_some());
    // Each record a place is read from, decoded on every core: one took 127 ms on Zed.
    let recorded: FxHashMap<&[u8], &EntryView<'_>> = (found.chunk_by(|a, b| a.0 == b.0))
        .filter(|of_name| !direct(of_name))
        .flatten()
        .map(|&(_, key, entry)| (key, entry))
        .collect();
    let recorded: Vec<_> = recorded.into_iter().collect();
    let ranks: FxHashMap<&[u8], Option<u64>> =
        par.iter(&recorded).map(|&(key, entry)| (key, bald_elf_replace_old::order_of(entry))).collect();
    let mut ordered = Vec::new();
    for of_name in found.chunk_by(|a, b| a.0 == b.0) {
        let direct = direct(of_name);
        let place = |&(_, key, entry): &(_, &'s [u8], &'s EntryView<'s>)| {
            Some((if direct { command(key) } else { ranks.get(key).copied().flatten() }?, key, entry))
        };
        let Some(mut order) = of_name.iter().map(place).collect::<Option<Vec<_>>>() else { continue };
        order.sort_unstable_by_key(|&(rank, ..)| rank);
        ordered.push((of_name[0].0, order));
    }
    ordered
}

/// The object whose copy of `name` the link keeps once the object whose
/// copy it kept has none: a changed one, by its place in `changed`, or one
/// of `held`; with the signature of its group.
pub struct Heir {
    pub changed: bool,
    pub index: usize,
    pub signature: Vec<u8>,
}

/// The [`Heir`] of each of `names` among the changed objects and the copies
/// given with it, the unchanged objects of `held` that define it. `None`
/// where the records do not tell, or a copy outside a COMDAT group competes.
pub fn heirs(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    held: &[Held<'_>],
    names: &[(&[u8], &[usize])],
) -> Vec<Option<Heir>> {
    let kept = image.globals(par, &names.iter().map(|&(name, _)| name).collect());
    let copied = |name: &&[u8]| kept.get(*name).copied().flatten().is_some_and(|symbol| copy(&symbol));
    let copied: FxHashSet<&[u8]> = names.iter().map(|&(name, _)| name).filter(copied).collect();
    let here: Vec<FxHashMap<&[u8], usize>> = changed.iter().map(|c| defined(&c.object, &copied)).collect();
    let order = Order::new(par, shelf);
    let first_of = |&(name, copies): &(&[u8], &[usize])| {
        let here = changed.iter().zip(&here).enumerate().filter(|(_, (_, defined))| defined.contains_key(name));
        let candidates = here
            .map(|(k, (c, _))| (c.key.clone(), true, k))
            .chain(copies.iter().map(|&index| (stable(&held[index].key), false, index)));
        let candidates: Vec<(String, bool, usize)> = candidates.filter(|_| copied.contains(name)).collect();
        let first = first(candidates.len(), |a, b| order.before(&candidates[a].0, &candidates[b].0)).ok()?;
        candidates.get(first).map(|&(_, changed, index)| (changed, index))
    };
    let heir =
        |(changed, index): (bool, usize), object: &Object<'_>, defined: &FxHashMap<&[u8], usize>, name: &[u8]| {
            let group = object.group_of.get(*defined.get(name)?).copied().flatten()?;
            let group = &object.groups[group];
            group.comdat.then(|| Heir { changed, index, signature: group.signature.to_vec() })
        };
    let mut heirs: Vec<Option<Heir>> = Vec::with_capacity(names.len());
    // Those of each unchanged object, which is read once.
    let mut unread: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
    for (n, name) in names.iter().enumerate() {
        heirs.push(first_of(name).and_then(|(is_changed, index)| {
            if !is_changed {
                unread.entry(index).or_default().push(n);
                return None;
            }
            heir((true, index), &changed[index].object, &here[index], name.0)
        }));
    }
    for (index, of) in unread {
        let Ok(object) = Object::parse(par, held[index].data) else { continue };
        let defined = defined(&object, &of.iter().map(|&n| names[n].0).collect());
        for n in of {
            heirs[n] = heir((false, index), &object, &defined, names[n].0);
        }
    }
    heirs
}

/// The section `object` first defines each global of `names` in.
fn defined<'n>(object: &Object<'_>, names: &FxHashSet<&'n [u8]>) -> FxHashMap<&'n [u8], usize> {
    let mut defined = FxHashMap::default();
    if names.is_empty() {
        return defined;
    }
    for (i, symbol) in object.symbols.iter().enumerate() {
        if symbol.binding() != STB_LOCAL
            && symbol.in_section()
            && let Some(&name) = names.get(object.symbol_name(i))
        {
            defined.entry(name).or_insert(symbol.shndx as usize);
        }
    }
    defined
}

/// A non-COMDAT weak definition without a slot can hide another input's
/// definition, including a strong one discarded by the previous GC. Read
/// only the selected providers of those names, leaving readers in place.
pub fn competitors<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &mut Vec<Changed<'a>>,
    shelf: &'a Shelf<'_, '_, '_>,
) -> Result<(), String> {
    let edited = changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none());
    let mut names = bald_elf_replace_copies::weak_candidates(edited.map(|c| (&c.object, &c.old.globals)));
    if names.is_empty() {
        return Ok(());
    }
    let globals = image.globals(par, &names.iter().map(Vec::as_slice).collect());
    names.retain(|name| !globals.contains_key(name) || changed.iter().any(|c| c.old.globals.contains_key(name)));
    if names.is_empty() {
        return Ok(());
    }
    let skip = changed.iter().map(|c| c.object.identity).collect();
    let (seen, held) = shelf.scan(par, &shelf.holding(par, &names), &names, &skip);
    if seen.incomplete.is_some() {
        return Err("a competing weak definition may be unreadable".into());
    }
    let selected = held.iter().filter(|h| h.selected);
    bald_elf_replace_moves::sooner_bytes(
        (image, shelf.loaded),
        "weak definitions",
        (selected.clone().map(|h| h.data), changed),
    )?;
    for h in selected {
        bald_elf_replace_moves::adopt(par, shelf.loaded, image, shelf.state, changed, &h.key, h.data, &shelf.copies)?;
    }
    // Of a name the image lacks, the first object with a COMDAT copy keeps
    // it: the full link collected that copy, and did not leave it out for another's.
    names.retain(|name| !globals.contains_key(name));
    let order = Order::new(par, shelf);
    let mut first: FxHashMap<Vec<u8>, (usize, Vec<u8>)> = FxHashMap::default();
    for (k, c) in changed.iter().enumerate() {
        for (i, symbol) in c.object.symbols.iter().enumerate().filter(|(_, s)| s.binding() != STB_LOCAL) {
            let Some(name) = names.get(c.object.symbol_name(i)).filter(|_| symbol.in_section()) else { continue };
            let group = c.object.group_of.get(symbol.shndx as usize).copied().flatten().map(|at| &c.object.groups[at]);
            let Some(group) = group.filter(|group| group.comdat) else { continue };
            let sooner = match first.get(name) {
                Some(&(held, _)) => order
                    .before(&c.key, &changed[held].key)
                    .ok_or("which copy of a weak definition comes first is not told")?,
                None => true,
            };
            if sooner {
                first.insert(name.clone(), (k, group.signature.to_vec()));
            }
        }
    }
    for (k, signature) in first.into_values() {
        if changed[k].old.was.is_some() {
            changed[k].old.takes.insert(signature);
        }
    }
    Ok(())
}
