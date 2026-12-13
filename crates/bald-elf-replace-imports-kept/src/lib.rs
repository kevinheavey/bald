//! The imports of a link that collects unused sections: it imports a name
//! only for a section it keeps, whatever the sections it drops name.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_imports::{owned, versioned, with_spellings};
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_state::Object;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use bald_input_name::{name_bytes_hash, name_confirm};
use rayon::prelude::*;
use rustc_hash::FxHashSet;

/// The global names `object` leaves undefined.
fn undefined<'a>(object: &'a bald_elf_replace_object::Object<'_>) -> impl Iterator<Item = &'a [u8]> {
    let global = |s: &bald_elf_replace_elf::Symbol| s.binding() != STB_LOCAL && s.shndx == u32::from(SHN_UNDEF);
    (0..object.symbols.len()).filter(move |&i| global(&object.symbols[i])).map(|i| object.symbol_name(i))
}

/// The global names `object`'s unwind records refer to.
fn unwinding<'a>(
    par: &bald_par::Par,
    object: &'a bald_elf_replace_object::Object<'_>,
) -> impl Iterator<Item = &'a [u8]> {
    let records = (0..object.elf.sections.len()).filter(|&i| object.section_name(i) == b".eh_frame");
    let global = |i: usize| object.symbols.get(i).is_some_and(|symbol| symbol.binding() != STB_LOCAL);
    let names = records.flat_map(|i| object.relocations_of(par, i)).map(|rela| rela.sym as usize);
    names.filter(move |&i| global(i)).map(|i| object.symbol_name(i))
}

/// The global names the changed objects define that no other input names
/// and the link neither exports (`exported`, of the new ones) nor refers
/// to itself (`required`): what defines one is kept for what reaches it.
pub fn unnamed(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    shelf: &Shelf<'_, '_, '_>,
    (exported, required): (&FxHashSet<Vec<u8>>, &FxHashSet<Vec<u8>>),
) -> FxHashSet<Vec<u8>> {
    let whole = || changed.iter().filter(|c| c.old.present.is_none());
    let defined = |c: &Changed<'_>| {
        let global = |(_, s): &(usize, &bald_elf_replace_elf::Symbol)| s.binding() != STB_LOCAL && s.in_section();
        let names = c.object.symbols.iter().enumerate().filter(global).map(|(i, _)| c.object.symbol_name(i).to_vec());
        names.collect::<Vec<_>>()
    };
    let mut names: FxHashSet<Vec<u8>> =
        whole().flat_map(defined).filter(|name| !exported.contains(name) && !required.contains(name)).collect();
    let named = shelf.named(par, &names, &whole().map(|c| c.key.clone()).collect());
    let exports = image.exports(par, &names.iter().map(Vec::as_slice).collect());
    names.retain(|name| !named.contains(name) && !exports.contains(name.as_slice()));
    names
}

/// A name as the cache keeps it: its length and two hashes.
type Key = (u32, u64, u64);

/// The names the sections the image keeps of `c` referred to before the
/// edit: what an earlier patch recorded of the sections it laid out, and
/// for an object as the full link had it, the relocation records the cache
/// keeps of each section the link placed. `None` where neither says.
fn before(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    c: &Changed<'_>,
    key: &dyn Fn(&[u8]) -> Key,
) -> Option<FxHashSet<Key>> {
    let record = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == c.key));
    let mut keys: FxHashSet<Key> = record.iter().flat_map(|record| &record.used).map(|name| key(name)).collect();
    if record.is_some_and(|record| record.present.is_none()) {
        return Some(keys);
    }
    let entry = bald_elf_replace_old::recorded(par, shelf.loaded, &c.key)?;
    let blob = bald_input_cache_fingerprint::decode_patch_blob(entry.patch).filter(|blob| blob.incremental)?;
    for &section in blob.jobs.keys() {
        for record in blob.relocation_snapshot(section)?.bytes.as_chunks::<24>().0 {
            let symbol = u32::from_le_bytes([record[12], record[13], record[14], record[15]]) as usize;
            let meta = symbol.checked_sub(entry.first_global as usize).and_then(|global| entry.meta.get(global));
            keys.extend(meta.map(|meta| (meta.len, meta.h, meta.c)));
        }
    }
    Some(keys)
}

/// The names of `keys`: those the changed objects still hold or the image
/// binds (`bound`), and the image's own definitions for the rest.
fn named(
    par: &bald_par::Par,
    image: &Image<'_>,
    (changed, bound): (&[Changed<'_>], &FxHashSet<&[u8]>),
    keys: &FxHashSet<Key>,
    key: &(dyn Fn(&[u8]) -> Key + Sync),
) -> Vec<Vec<u8>> {
    let held = changed.iter().flat_map(|c| (0..c.object.symbols.len()).map(|i| c.object.symbol_name(i)));
    let mut names: FxHashSet<&[u8]> =
        held.chain(bound.iter().copied()).filter(|name| keys.contains(&key(name))).collect();
    // A large image has a million names to hash: only for a name the
    // changed objects hold no longer.
    if let (Some(table), Some(symbols)) = (image.symtab.filter(|_| names.len() < keys.len()), image.symbols(par)) {
        let defined = par.iter(symbols).filter(|symbol| symbol.shndx != u32::from(SHN_UNDEF));
        let of_image = defined.filter_map(|symbol| image.elf.symbol_name(table, *symbol));
        names.extend(of_image.filter(|name| keys.contains(&key(name))).collect::<Vec<_>>());
    }
    names.into_iter().map(<[u8]>::to_vec).collect()
}

/// What a patch's imports are not, once it knows the sections it keeps.
pub struct Settled {
    /// The imports it would add that no section it keeps uses.
    pub dead: Vec<Vec<u8>>,
    /// The imports earlier patches added that no kept section uses now.
    pub lost: Vec<Vec<u8>>,
    /// Each changed object's key with the names its sections a full link
    /// keeps use, and the `.symtab` entry the full link's records tell it by.
    pub used: Vec<(String, Vec<Vec<u8>>, u32)>,
    /// Unchanged objects to lay out again, and the names that go: `bald_elf_replace_drops::harmless`.
    pub relay: (Vec<String>, Vec<Vec<u8>>),
}

/// Keep the same owner and live references on every matching placed record.
pub fn record_uses(objects: &mut [Object], uses: Vec<(String, Vec<Vec<u8>>, u32)>) {
    for (key, names, owner) in uses {
        let placed = objects.iter_mut().filter(|object| object.key == key);
        placed.for_each(|object| (object.used, object.owner) = (names.clone(), owner));
    }
}

// Re-placed objects lack an unbroken path through the original cache.
// Their recorded uses count until they are themselves replaced.
fn retained_uses<'a>(
    records: impl Iterator<Item = &'a Object>,
    changed: impl Fn(&str) -> bool,
) -> impl Iterator<Item = &'a [u8]> {
    records
        .filter(move |object| object.present.is_none() && !changed(&object.key))
        .flat_map(|object| object.used.iter().map(Vec::as_slice))
}

struct Uses<C, R> {
    current: C,
    retained: R,
}

impl<C: Fn(&[u8]) -> bool, R: Fn(&[u8]) -> bool> Uses<C, R> {
    fn holds(&self, name: &[u8]) -> bool {
        (self.current)(name) || (self.retained)(name)
    }

    // Another object naming this weak definition warrants following that
    // object. Naming alone cannot turn a detached cycle into a root.
    fn wanted(&self, name: &[u8], named: impl FnOnce() -> bool) -> bool {
        self.holds(name) || named()
    }
}

#[cfg(test)]
mod history;

/// The imports a patch would add, those earlier patches added, and those
/// it takes out already.
pub type Imports<'a> = (&'a [Vec<u8>], &'a [Vec<u8>], &'a [Vec<u8>]);

/// Compare what a patch decided by the names its objects hold with `kept`,
/// the global names the sections it lays out refer to.
///
/// An import it would add (`added`) that no section a full link keeps
/// uses is left out. A name such a section of a changed object used before
/// the edit and none uses now has lost a use: an import of the image's
/// (without those the patch takes out already, `gone`) then stays for an
/// unchanged object's kept section, goes if an earlier patch added it
/// (`removable`), and takes a full link otherwise; and what an unchanged
/// object defines takes a full link unless another kept section uses it,
/// for a full link may drop it, with what only it uses. Any import that
/// goes while a section only the patch keeps uses it takes a full link.
pub fn settle(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    shelf: &Shelf<'_, '_, '_>,
    (kept, reach): (&bald_elf_replace_resolve_kept::Names<'_>, Option<&bald_elf_replace_reach::Reach>),
    (added, removable, gone): Imports<'_>,
) -> Result<Settled, String> {
    if kept.thread_local {
        return Err("thread-local data nothing uses any more shapes each thread's block".into());
    }
    let used = &kept.used;
    let stays = |name: &Vec<u8>| match kept.unsure.contains(name.as_slice()) {
        true => Err(format!("only code a full link drops uses {}", String::from_utf8_lossy(name))),
        false => Ok(()),
    };
    let dead: Vec<Vec<u8>> = added.iter().filter(|name| !used.contains(name.as_slice())).cloned().collect();
    dead.iter().try_for_each(stays)?;
    let versioned = versioned(par, image);
    let either = |holds: &dyn Fn(&[u8]) -> bool, name: &[u8]| {
        holds(name) || versioned.get(name).is_some_and(|spelled| holds(spelled))
    };
    let whole: Vec<&Changed<'_>> = changed.iter().filter(|c| c.old.present.is_none()).collect();
    let key = |name: &[u8]| (name.len() as u32, name_bytes_hash(name), name_confirm(shelf.keys, name));
    // The names that lost a use, where the records say what was used.
    let was: Option<Vec<FxHashSet<Key>>> = whole.iter().map(|c| before(par, shelf, c, &key)).collect();
    let still: FxHashSet<Key> = used.iter().map(|name| key(name)).collect();
    let went: Option<FxHashSet<Key>> =
        was.map(|was| was.into_iter().flatten().filter(|key| !still.contains(key)).collect());
    let now: FxHashSet<&[u8]> = whole.iter().flat_map(|c| undefined(&c.object)).collect();
    // A name the records do not show used may have been, in the unwind records or by an object of which nothing
    // says: it counts as one that lost a use if a changed object named it and names it no longer, or in unwind records.
    let unwound: FxHashSet<&[u8]> = whole.iter().flat_map(|c| unwinding(par, &c.object)).collect();
    let held = bald_elf_replace_imports::named::named_before(par, shelf, whole.iter().map(|c| c.key.as_str()));
    let lost_use = |name: &[u8]| match &went {
        Some(went) => went.contains(&key(name)) || unwound.contains(name) || held(name) && !now.contains(name),
        None => now.contains(name) || held(name),
    };
    // A shared library binds its own exports as it does imports; a binding
    // in a changed object's own slots goes with them.
    let own = owned(changed);
    let bound: FxHashSet<&[u8]> = image.import_names(par).into_iter().chain(image.bound_exports(par, &own)).collect();
    let unsure: FxHashSet<Vec<u8>> = (bound.iter().copied())
        .filter(|name| !gone.iter().any(|gone| gone == name))
        .filter(|name| !either(&|name| used.contains(name), name) && either(&lost_use, name))
        .map(<[u8]>::to_vec)
        .collect();
    // What an unchanged object (or one a patch only adds sections to) defines, the image has, and lost a use.
    let defines = |c: &&Changed<'_>, name: &[u8]| {
        let laid_out = |i: usize| {
            let symbol = c.object.symbols[i];
            let placed = c.old.present.as_ref().is_some_and(|present| present.contains_key(&(symbol.shndx as usize)));
            c.object.symbol_name(i) == name && symbol.in_section() && !placed
        };
        (c.old.present.is_none() && c.old.globals.contains_key(name)) || (0..c.object.symbols.len()).any(laid_out)
    };
    let mut defined: FxHashSet<Vec<u8>> = match &went {
        Some(went) if !went.is_empty() => named(par, image, (changed, &bound), went, &key).into_iter().collect(),
        _ => FxHashSet::default(),
    };
    defined.retain(|name| !bound.contains(name.as_slice()));
    // A changed object's own such definition keeps its address, and so its section, unless unpinned.
    let mut own_defined: FxHashSet<_> = defined.extract_if(|n| changed.iter().any(|c| defines(&c, n))).collect();
    let both: FxHashSet<&[u8]> = defined.iter().chain(&own_defined).map(Vec::as_slice).collect();
    let (exported, held_by_image) = (image.exports(par, &both), image.globals(par, &both));
    defined.retain(|name| held_by_image.contains_key(name) && !exported.contains(name));
    own_defined.retain(|name| held_by_image.contains_key(name) && !exported.contains(name));
    // What tells each object in the full link's records.
    let owner = |key: &str| {
        let record = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == key));
        let recorded =
            || bald_elf_replace_old::order(par, shelf.loaded, key).and_then(|order| u32::try_from(order).ok());
        record.map_or_else(recorded, |record| Some(record.owner)).unwrap_or(u32::MAX)
    };
    let laid = |k: usize, c: &Changed<'_>| {
        let record = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == c.key));
        let kept_before =
            record.filter(|_| c.old.present.is_some()).into_iter().flat_map(|record| record.used.iter().cloned());
        let names: FxHashSet<Vec<u8>> = kept.of[k].iter().map(|name| name.to_vec()).chain(kept_before).collect();
        (c.key.clone(), names.into_iter().collect(), owner(&c.key))
    };
    let used_by = changed.iter().enumerate().map(|(k, c)| laid(k, c)).collect();
    if unsure.is_empty() && defined.is_empty() && own_defined.is_empty() {
        return Ok(Settled { dead, lost: Vec::new(), used: used_by, relay: Default::default() });
    }
    let skip = whole.iter().map(|c| c.object.identity).collect();
    let keys: FxHashSet<&str> = whole.iter().map(|c| c.key.as_str()).collect();
    let asked: FxHashSet<Vec<u8>> =
        with_spellings(&unsure, &versioned).into_iter().chain(defined.iter().chain(&own_defined).cloned()).collect();
    // An unchanged object's section counts for a use while the chain of references that kept it holds:
    // through no object that changes now, or that a patch laid out again.
    let again = shelf.state.iter().flat_map(|state| &state.objects).filter(|object| object.present.is_none());
    let moved: FxHashSet<u32> = again.map(|object| object.owner).chain(whole.iter().map(|c| owner(&c.key))).collect();
    let owners = std::cell::RefCell::new(rustc_hash::FxHashMap::<String, u32>::default());
    // An unchanged object is asked of by its key in the cache, which finds its record at once: by a codegen
    // unit's stable name every record is looked through, and a Rust program's edit asks of thousands.
    let orders = std::cell::OnceCell::new();
    let records: rustc_hash::FxHashMap<&str, _> =
        shelf.state.iter().flat_map(|state| &state.objects).map(|object| (object.key.as_str(), object)).collect();
    let recorded = |key: &str| {
        let record = records.get(bald_elf_replace_old::stable(key).as_str());
        let order = || {
            let told =
                orders.get_or_init(|| bald_elf_replace_old::orders(par, shelf.loaded)).get(key.as_bytes()).copied();
            told.or_else(|| bald_elf_replace_old::order(par, shelf.loaded, key))
                .and_then(|order| u32::try_from(order).ok())
        };
        record.map_or_else(order, |record| Some(record.owner)).unwrap_or(u32::MAX)
    };
    let noted = std::cell::RefCell::new(Vec::new());
    // What the sections a full link keeps of objects a patch laid out again, and this edit leaves, use:
    // their records say so where no chain does (a root's own object, laid out again, holds no chain).
    let records_by_key = shelf.state.iter().flat_map(|state| &state.objects);
    let laid_again: FxHashSet<&[u8]> = retained_uses(records_by_key, |key| keys.contains(key)).collect();
    let uses = Uses { current: |name: &[u8]| used.contains(name), retained: |name: &[u8]| laid_again.contains(name) };
    // Recover chains broken by the edit from the new live references.
    let facts =
        std::cell::RefCell::new(rustc_hash::FxHashMap::<String, Option<bald_elf_replace_drops::Facts>>::default());
    // Owners back to keys, for a chain that comes to a changed object.
    let keyed = std::cell::OnceCell::new();
    // The unchanged objects that name each global name, by its key.
    let naming = std::cell::OnceCell::new();
    let name_key = key;
    let rescued = |owner: u32, section: usize| {
        let keyed = keyed.get_or_init(|| {
            let orders = orders.get_or_init(|| bald_elf_replace_old::orders(par, shelf.loaded));
            let mut keyed: rustc_hash::FxHashMap<u32, String> = (orders.iter())
                .filter_map(|(key, &order)| {
                    Some((u32::try_from(order).ok()?, std::str::from_utf8(key).ok()?.to_owned()))
                })
                .collect();
            keyed.extend(records.values().map(|record| (record.owner, record.key.clone())));
            keyed
        });
        let (Some(key), Some(reach)) = (keyed.get(&owner), reach) else { return false };
        let mut facts = facts.borrow_mut();
        // The unchanged objects that name each global name, read once a walk needs them.
        let naming = || {
            naming.get_or_init(|| {
                let mut naming = rustc_hash::FxHashMap::<Key, Vec<&str>>::default();
                for (path, entry) in shelf.loaded.index.iter() {
                    let Ok(path) = std::str::from_utf8(path) else { continue };
                    if keys.contains(bald_elf_replace_old::stable(path).as_str()) {
                        continue;
                    }
                    for meta in entry.meta.iter().filter(|meta| meta.flags & 1 << 20 == 0) {
                        naming.entry((meta.len, meta.h, meta.c)).or_default().push(path);
                    }
                }
                naming
            })
        };
        // A weak definition counts where the walk can follow its name: to a use, or to another object.
        let wanted = |name: &[u8]| uses.wanted(name, || naming().contains_key(&name_key(name)));
        // From the section, through those that refer to it: of its object, and of the unchanged objects
        // that name what it defines (`f12`, which another object's `f4` calls, outlives the chain through
        // `f9` that first reached it).
        let changed = |other: u32| moved.contains(&other);
        let (mut queue, mut seen) = (vec![(key.clone(), owner, section)], FxHashSet::default());
        while let Some((key, owner, at)) = queue.pop() {
            if !seen.insert((owner, at)) {
                continue;
            }
            if seen.len() > 256 || facts.len() > 32 {
                return false;
            }
            let Some(of) = facts
                .entry(key.clone())
                .or_insert_with(|| bald_elf_replace_drops::Facts::of(par, shelf, &key, image, &wanted))
            else {
                return false;
            };
            let defined = of.defines.get(&at).cloned().unwrap_or_default();
            if defined.iter().any(|name| uses.holds(name)) {
                return true;
            }
            for &from in of.referred.get(&at).into_iter().flatten() {
                if reach.holds(owner, from, &changed) {
                    return true;
                }
                queue.push((key.clone(), owner, from));
            }
            if defined.is_empty() {
                continue;
            }
            for name in &defined {
                for &other in naming().get(&name_key(name)).into_iter().flatten() {
                    let other_owner = recorded(other);
                    if other_owner == u32::MAX || other == key {
                        continue;
                    }
                    // A name many objects use is asked of in a few, each user's chain first.
                    if facts.len() > 32 {
                        return false;
                    }
                    let Some(of) = facts
                        .entry(other.to_owned())
                        .or_insert_with(|| bald_elf_replace_drops::Facts::of(par, shelf, other, image, &wanted))
                    else {
                        return false;
                    };
                    for &from in of.naming.get(name.as_slice()).into_iter().flatten() {
                        if reach.holds(other_owner, from, &changed) {
                            return true;
                        }
                        queue.push((other.to_owned(), other_owner, from));
                    }
                }
            }
        }
        false
    };
    let held = |key: &str, section: usize| {
        let owner = *owners.borrow_mut().entry(key.to_owned()).or_insert_with(|| recorded(key));
        // (A changed object of no owner is a codegen unit the link did not
        // have, on no chain it noted, or one whose sections the record
        // names by no owner: a chain through it holds for no one.)
        let changed = |other: u32| moved.contains(&other);
        reach.is_some_and(|reach| reach.holds_rescued(owner, section, (&changed, &rescued), &mut noted.borrow_mut()))
    };
    let users = (&skip, &keys, &held as &bald_elf_replace_inputs_tables::Kept<'_>);
    let live = shelf.live_users(par, &asked, users).ok_or("the sections that still use a name are not told")?;
    // A full link drops what defines the others, and what only that keeps.
    let unused = defined.into_iter().filter(|name| !live.contains(name)).collect();
    let mut relay = bald_elf_replace_drops::harmless(par, image, shelf, unused, (&bound, used), users)?;
    relay.1.extend(own_defined.into_iter().filter(|name| !live.contains(name)));
    let lost: Vec<Vec<u8>> = unsure.into_iter().filter(|name| !either(&|name| live.contains(name), name)).collect();
    lost.iter().try_for_each(stays)?;
    if let Some(name) = lost.iter().find(|name| !removable.contains(name)) {
        let name = String::from_utf8_lossy(name);
        return Err(format!("{name} loses its last use in a section the link keeps"));
    }
    Ok(Settled { dead, lost, used: used_by, relay })
}
