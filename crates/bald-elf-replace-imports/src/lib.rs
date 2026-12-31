use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_inputs_tables::Tables;
use bald_elf_types::{SHN_UNDEF, STB_GLOBAL, STB_LOCAL, STB_WEAK};
use rayon::iter::ParallelIterator as _;
use rustc_hash::FxHashSet;
use std::cell::OnceCell;
pub mod listed;
pub mod named;
#[cfg(test)]
mod tests;
/// Undefined weak names resolved to zero may have no output symbol at all.
/// Only genuinely new definitions need this unchanged-input proof.
pub fn added<'s>(
    par: &bald_par::Par,
    (names, strong): (&FxHashSet<Vec<u8>>, &FxHashSet<Vec<u8>>),
    changed: &[Changed<'_>],
    shelf: &'s Shelf<'_, '_, '_>,
    tables: &OnceCell<Tables<'s>>,
) -> Result<(), String> {
    if names.is_empty() || !named::may_meet(par, shelf, names, strong) {
        return Ok(());
    }
    duplicated(par, strong, changed, shelf)?;
    if !named::may_reference(par, shelf, names) {
        return Ok(());
    }
    let skip = changed.iter().map(|c| c.object.identity).collect();
    let narrowed = OnceCell::new();
    let used = (shelf.asked(par, tables, &narrowed, names))
        .live_references(par, names, &skip, (shelf.state, shelf.loaded, None))
        .ok_or("cannot prove new bindings")?;
    if let Some(name) = used.iter().next() {
        return Err(format!("{} was unresolved in unchanged code", String::from_utf8_lossy(name)));
    }
    Ok(())
}
/// Fail where an unchanged object defines one of `strong`, names changed
/// objects newly define strongly: the image lacks a definition nothing
/// used, which a full link still finds twice.
pub fn duplicated(
    par: &bald_par::Par,
    strong: &FxHashSet<Vec<u8>>,
    changed: &[Changed<'_>],
    shelf: &Shelf<'_, '_, '_>,
) -> Result<(), String> {
    if strong.is_empty() {
        return Ok(());
    }
    let keys = changed.iter().map(|c| c.key.as_str()).collect();
    match shelf.defined_strongly(par, strong, &keys) {
        Some(name) => Err(format!("{} is defined in unchanged code too", String::from_utf8_lossy(name))),
        None => Ok(()),
    }
}
/// Fail where a changed object newly defines strongly (outside of a COMDAT
/// group) a name of `strong` that another object defines strongly too,
/// changed or not. The plan sees that only of definitions it lays out, and
/// a full link reports also one that it collects. `had` tells the names that
/// the image or a changed object had: the others are [`duplicated`]'s.
pub fn doubled(
    par: &bald_par::Par,
    strong: &FxHashSet<Vec<u8>>,
    changed: &[Changed<'_>],
    shelf: &Shelf<'_, '_, '_>,
    had: &dyn Fn(&[u8]) -> bool,
) -> Result<(), String> {
    if strong.is_empty() {
        return Ok(());
    }
    let mut defined: FxHashSet<&Vec<u8>> = FxHashSet::default();
    for c in changed {
        for (i, symbol) in c.object.symbols.iter().enumerate().filter(|(_, s)| s.binding() == STB_GLOBAL) {
            let grouped = || c.object.group_of.get(symbol.shndx as usize).copied().flatten().is_some();
            if symbol.in_section()
                && let Some(name) = strong.get(c.object.symbol_name(i))
                && !grouped()
                && !defined.insert(name)
            {
                return Err(format!("{} is defined by two changed objects", String::from_utf8_lossy(name)));
            }
        }
    }
    let second = defined.into_iter().filter(|name| had(name)).cloned().collect();
    duplicated(par, &second, changed, shelf)
}
/// Each versioned import's name as an object may spell a reference to
/// it: `name@VERSION`.
pub fn versioned(par: &bald_par::Par, image: &Image<'_>) -> rustc_hash::FxHashMap<Vec<u8>, Vec<u8>> {
    let names: FxHashSet<&[u8]> = image.import_names(par);
    let spelled = |(name, import): (Vec<u8>, bald_elf_replace_image::Import)| {
        let version = image.import_version(import.index).ok().flatten()?;
        let spelled = [name.as_slice(), b"@", version].concat();
        Some((name, spelled))
    };
    image.imports(par, &names).into_iter().filter_map(spelled).collect()
}

/// `names` with the versioned spellings of those that have one.
pub fn with_spellings(
    names: &FxHashSet<Vec<u8>>,
    versioned: &rustc_hash::FxHashMap<Vec<u8>, Vec<u8>>,
) -> FxHashSet<Vec<u8>> {
    names.iter().chain(names.iter().filter_map(|name| versioned.get(name))).cloned().collect()
}

/// The exact input spellings of strong global undefined references.
fn strong_names<'a>(object: &'a bald_elf_replace_object::Object<'_>) -> impl Iterator<Item = &'a [u8]> {
    object
        .symbols
        .iter()
        .enumerate()
        .filter(|(_, s)| s.shndx == u32::from(SHN_UNDEF) && s.binding() != STB_LOCAL && s.binding() != STB_WEAK)
        .map(|(i, _)| object.symbol_name(i))
}

fn strong_reference(names: &FxHashSet<&[u8]>, name: &[u8], spelled: Option<&[u8]>) -> bool {
    names.contains(name) || spelled.is_some_and(|spelled| names.contains(spelled))
}

/// Whether an address is in a range the patch replaces of `changed`. Each
/// range ends where the farthest of those that start no later does: an
/// image's bindings are many, and so are an edit's sections.
pub fn owned(changed: &[Changed<'_>]) -> impl Fn(u64) -> bool {
    let ranges = changed.iter().flat_map(|c| c.old.replaced());
    let mut taken: Vec<(u64, u64)> = ranges.map(|&(start, size, _)| (start, start + size.max(1))).collect();
    taken.sort_unstable();
    taken.iter_mut().fold(0, |reach, range| {
        range.1 = range.1.max(reach);
        range.1
    });
    move |at| taken[..taken.partition_point(|&(start, _)| start <= at)].last().is_some_and(|&(_, end)| at < end)
}

/// Returns the imports a patch can take out
/// (`bald_elf_replace_unbind::Removable`, with those earlier patches `added`) that nothing refers to any more.
pub fn prove<'s>(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    shelf: &'s Shelf<'_, '_, '_>,
    tables: &OnceCell<Tables<'s>>,
    undefined: &FxHashSet<Vec<u8>>,
    added: &[Vec<u8>],
) -> Result<Vec<Vec<u8>>, String> {
    // A surviving strong changed reference proves the binding without scanning inputs.
    let strong: FxHashSet<&[u8]> = changed.iter().flat_map(|c| strong_names(&c.object)).collect();
    // An object may name an import with its version (`.symver f,f@V2`):
    // a reference by that spelling is one to the import.
    let versioned = versioned(par, image);
    let spelled = |name: &[u8]| versioned.get(name).map(Vec::as_slice);
    // By a changed object the patch lays out whole.
    let (before, longest) =
        named::before_and_limit(par, shelf, changed.iter().filter(|c| c.old.present.is_none()).map(|c| c.key.as_str()));
    let named = |name: &[u8]| name.len() <= longest && (before(name) || spelled(name).is_some_and(&before));
    let names =
        |name: &[u8]| undefined.contains(name) || spelled(name).is_some_and(|spelled| undefined.contains(spelled));
    let affected: FxHashSet<&[u8]> =
        image.import_names(par).into_iter().filter(|name| named(name) || names(name)).collect();
    let imports = image.imports(par, &affected);
    if imports.iter().any(|(name, import)| import.weak && strong_reference(&strong, name, spelled(name))) {
        return Err("an import gained a strong reference".into());
    }
    let removable = bald_elf_replace_unbind::Removable::new(par, image, added);
    let mut weakened: Vec<Vec<u8>> = Vec::new();
    let candidates: FxHashSet<Vec<u8>> = imports
        .iter()
        .filter(|(name, import)| !import.weak && !strong_reference(&strong, name, spelled(name)))
        .map(|(name, _)| name.clone())
        .collect();
    if !candidates.is_empty() {
        let skip = changed.iter().map(|c| c.object.identity).collect();
        let (asked, narrowed) = (with_spellings(&candidates, &versioned), OnceCell::new());
        let remaining = (shelf.asked(par, tables, &narrowed, &asked))
            .reference_strength::<true>(par, &asked, &skip)
            .ok_or("cannot prove import reference strength")?;
        let remains = |name: &Vec<u8>| {
            remaining.contains(name) || spelled(name).is_some_and(|spelled| remaining.contains(spelled))
        };
        // One a patch can take out goes if no reference is left at all,
        // which the next proof finds.
        weakened.extend(candidates.into_iter().filter(|name| !remains(name)));
        if weakened.iter().any(|name| !removable.has(name)) {
            return Err("an import lost its last strong reference".into());
        }
    }
    let mut unimported = Vec::new();
    // A shared library binds its own exports as it does imports: the
    // last reference to one takes its slot with it.
    // A binding in a changed object's own slots goes with them.
    let own = owned(changed);
    let bound = image.bound_exports(par, &own);
    // One of them the objects define is referred to where a relocation
    // of theirs names it.
    let mut referred: FxHashSet<&[u8]> = FxHashSet::default();
    for c in changed.iter().filter(|_| !bound.is_empty()) {
        for section in 0..c.object.elf.sections.len() {
            referred.extend(c.object.relocations_of(par, section).iter().map(|r| c.object.symbol_name(r.sym as usize)));
        }
    }
    // Of a shared library's many bindings, few were named by these
    // objects. Check those names in parallel before inspecting the edits.
    let by_name = |name: &&[u8]| named(name);
    let held: Vec<_> = if bound.len() < 1 << 16 {
        bound.into_iter().filter(by_name).collect()
    } else {
        par.iter(&bound).copied().filter(by_name).collect()
    };
    // The names that the changed objects define now.
    let defined = std::cell::LazyCell::new(|| {
        let symbols = |c: &'_ Changed<'_>| -> Vec<Vec<u8>> {
            let placed = c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.in_section());
            placed.map(|(index, _)| c.object.symbol_name(index).to_vec()).collect()
        };
        changed.iter().flat_map(symbols).collect::<FxHashSet<Vec<u8>>>()
    });
    let possibly_lost: FxHashSet<Vec<u8>> = image
        .import_names(par)
        .into_iter()
        .filter(by_name)
        .chain(held)
        .filter(|name| {
            // An export the objects no longer define goes, bindings and all.
            let went = changed.iter().any(|c| c.old.globals.contains_key(*name)) && !defined.contains(*name);
            !went && !referred.contains(*name) && !names(name)
        })
        .map(<[u8]>::to_vec)
        .collect();
    if !possibly_lost.is_empty() {
        // An object the patch only adds sections to keeps its others, and what they refer to.
        let whole = changed.iter().filter(|c| c.old.present.is_none());
        let skip = whole.map(|c| c.object.identity).collect();
        let (asked, narrowed) = (with_spellings(&possibly_lost, &versioned), OnceCell::new());
        let tables = shelf.asked(par, tables, &narrowed, &asked);
        let used = tables.references(par, &asked, &skip).ok_or("cannot prove existing import references")?;
        let uses = |name: &Vec<u8>| used.contains(name) || spelled(name).is_some_and(|spelled| used.contains(spelled));
        let mut lost: FxHashSet<Vec<u8>> = possibly_lost.into_iter().filter(|name| !uses(name)).collect();
        // One that no object leaves undefined may be referred to by the
        // objects that define it, as a full link found.
        if !lost.is_empty() {
            let users = tables.users(par, &lost).ok_or("cannot prove which objects refer to a definition")?;
            let unchanged: Vec<_> =
                users.into_iter().filter(|(_, data)| !skip.contains(&(data.as_ptr() as usize))).collect();
            let referred = bald_elf_replace_drops::referred(par, shelf, &unchanged, &lost);
            lost.retain(|name| !referred.contains(name));
        }
        let (taken, kept): (Vec<_>, Vec<_>) = lost.into_iter().partition(|name| removable.has(name));
        if let Some(name) = kept.first() {
            return Err(format!("{} loses its last import reference", String::from_utf8_lossy(name)));
        }
        unimported = taken;
    }
    // A weak reference that remains would bind the import weakly.
    let taken: FxHashSet<&Vec<u8>> = unimported.iter().collect();
    if weakened.iter().any(|name| !taken.contains(name)) {
        return Err("an import lost its last strong reference".into());
    }
    Ok(unimported)
}

/// The non-default undefined references an edit adds (by name) and drops
/// (by the cache's name hashes), each with its visibility.
#[derive(Default)]
pub struct Visibility {
    added: Vec<(Vec<u8>, u8)>,
    dropped: Vec<(u64, u64, u32, u8)>,
    /// The names an object no longer mentions, by the cache's hashes, and
    /// those it defines at default visibility. The cache does not say what
    /// visibility its old definition of a name had, and every object's view
    /// of a name constrains the visibility a full link gives it.
    gone: Vec<(u64, u64, u32)>,
    plain: FxHashSet<Vec<u8>>,
    /// The names an object defined hidden or internal, by the cache's
    /// hashes, that it no longer views so.
    lost: Vec<(u64, u64, u32)>,
}

/// How `object`'s non-default undefined references differ from the ones the
/// cache records for `key`.
pub fn visibility(
    par: &bald_par::Par,
    loaded: &bald_input_cache_format::Loaded<'_>,
    key: &str,
    object: &bald_elf_replace_object::Object<'_>,
    keys: &bald_input_name::NameHashKeys,
    changes: &mut Visibility,
) {
    let entry = bald_elf_replace_old::recorded(par, loaded, key);
    let mask = bald_input_types::GsymMeta::REFERENCE_VISIBILITY;
    let mut old: FxHashSet<_> = entry
        .into_iter()
        .flat_map(|entry| entry.meta())
        .filter(|m| m.flags & mask != 0)
        .map(|m| (m.h, m.c, m.len, ((m.flags & mask) >> 9) as u8))
        .collect();
    let mut gone: FxHashSet<_> = entry.into_iter().flat_map(|entry| entry.meta()).map(|m| (m.h, m.c, m.len)).collect();
    let defined = bald_input_types::GsymMeta::DEFINITION_VISIBILITY;
    let mut guarded: FxHashSet<_> = (entry.into_iter().flat_map(|entry| entry.meta()))
        .filter(|m| (m.flags & defined) >> 17 == 3)
        .map(|m| (m.h, m.c, m.len))
        .collect();
    let mut lost: FxHashSet<_> = (entry.into_iter().flat_map(|entry| entry.meta()))
        .filter(|m| matches!((m.flags & defined) >> 17, 1 | 2))
        .map(|m| (m.h, m.c, m.len))
        .collect();
    for (i, symbol) in object.symbols.iter().enumerate() {
        if symbol.binding() != STB_LOCAL {
            let name = object.symbol_name(i);
            let hashes =
                (bald_input_name::name_bytes_hash(name), bald_input_name::name_confirm(keys, name), name.len() as u32);
            gone.remove(&hashes);
            if matches!(symbol.visibility(), 1 | 2) {
                lost.remove(&hashes);
            }
            if symbol.visibility() == 3 {
                guarded.remove(&hashes);
            }
            if symbol.shndx != 0 && symbol.visibility() == 0 {
                changes.plain.insert(name.to_vec());
            }
        }
        if symbol.binding() == STB_LOCAL || symbol.shndx != 0 || symbol.visibility() == 0 {
            continue;
        }
        let name = object.symbol_name(i);
        let hashes = (
            bald_input_name::name_bytes_hash(name),
            bald_input_name::name_confirm(keys, name),
            name.len() as u32,
            symbol.visibility(),
        );
        if !old.remove(&hashes) {
            changes.added.push((name.to_vec(), symbol.visibility()));
        }
    }
    changes.dropped.extend(old);
    // A protected definition it no longer has is a view that went, though
    // it may name the symbol still.
    changes.gone.extend(gone.union(&guarded).copied());
    changes.lost.extend(lost);
}

impl Visibility {
    /// Prove a full link would give every name these references constrain
    /// the visibility the image records for it, and export nothing more.
    ///
    /// A reference that comes changes nothing where the image already holds
    /// its definition at that visibility, as rustc's hidden items are; the
    /// names it lacks are returned for [`defined`]. One
    /// that goes may leave its name default again: that shows only in
    /// `.symtab`, unless the link would then export the name (`exported`) or
    /// a shared library uses it.
    pub fn prove(
        &self,
        par: &bald_par::Par,
        image: &Image<'_>,
        shelf: &Shelf<'_, '_, '_>,
        keys: &bald_input_name::NameHashKeys,
        exported: &dyn Fn(&[u8]) -> bool,
        lld: bool,
    ) -> Result<Vec<(Vec<u8>, u8)>, String> {
        let refused = || "a dropped undefined visibility needs a full link".to_string();
        // A protected name the image exports is exported protected by the
        // strictest view of it. Where a changed object drops its view, or
        // defines the name default, a full link may export it default: the
        // loader sees which.
        if let Some(table) = image.dynsym.filter(|_| !self.gone.is_empty() || !self.plain.is_empty()) {
            for &symbol in image.dynamic_symbols(par).ok_or("the image's .dynsym is malformed")? {
                // Most exports have default visibility. Skip them before
                // reading their names from a potentially large .dynstr.
                if symbol.visibility() == 0 || symbol.shndx == 0 {
                    continue;
                }
                let Some(name) = image.elf.symbol_name(table, symbol) else { continue };
                let hashes = (
                    bald_input_name::name_bytes_hash(name),
                    bald_input_name::name_confirm(keys, name),
                    name.len() as u32,
                );
                if self.plain.contains(name) || self.gone.contains(&hashes) {
                    return Err("a changed view of a protected export needs a full link".into());
                }
            }
        }
        let names: FxHashSet<&[u8]> = self.added.iter().map(|(name, _)| name.as_slice()).collect();
        let held = image.globals(par, &names);
        // A name the image lacks waits for `defined`: a changed object may
        // newly define it, as rustc gives a new generic instance to another
        // codegen unit, or an unchanged one in a section the image dropped.
        let mut pending = Vec::new();
        for (name, visibility) in &self.added {
            match held.get(name) {
                Some(symbol) if symbol.is_some_and(|s| s.visibility() == *visibility) => {}
                // A GNU link wrote it local and cleared its visibility: one
                // more view that hides it changes nothing.
                Some(Some(s)) if !lld && s.binding() == STB_LOCAL && s.visibility() == 0 => {}
                Some(_) => return Err(unproved(name)),
                None => pending.push((name.clone(), *visibility)),
            }
        }
        if self.dropped.is_empty() {
            return Ok(pending);
        }
        let lengths: FxHashSet<u32> = self.dropped.iter().map(|&(_, _, len, _)| len).collect();
        let mut wanted: FxHashSet<_> = self.dropped.iter().copied().collect();
        let mut freed = FxHashSet::default();
        for &(name, symbol) in image.named_globals(par) {
            if symbol.visibility() == 0 || !lengths.contains(&(name.len() as u32)) {
                continue;
            }
            let hashes = (
                bald_input_name::name_bytes_hash(name),
                bald_input_name::name_confirm(keys, name),
                name.len() as u32,
                symbol.visibility(),
            );
            if wanted.remove(&hashes) {
                if exported(name) {
                    return Err(refused());
                }
                freed.insert(name.to_vec());
            }
        }
        // A name the image does not hold at that visibility was undefined,
        // or is one a GNU link wrote local with its visibility cleared:
        // `kept` asks the other objects whether they hide it still.
        wanted.retain(|&(_, _, _, visibility)| !matches!(visibility, 1 | 2));
        let dsos = shelf.others.dsos(par, &freed)?;
        if !wanted.is_empty() || !dsos.undefined.is_empty() || !dsos.defined.is_empty() {
            return Err(refused());
        }
        Ok(pending)
    }
}

impl Visibility {
    /// Drop from `referred` the names another view hides still: a changed
    /// object that names one hidden now, or another input whose record
    /// has it hidden, as a definition or a reference. A name has the
    /// strictest of its views, so the hidden view that went changes
    /// nothing: rustc's items are all hidden where they are defined.
    fn hidden_still(
        &self,
        referred: &mut FxHashSet<(u64, u64, u32)>,
        keys: &bald_input_name::NameHashKeys,
        changed: &[Changed<'_>],
        shelf: &Shelf<'_, '_, '_>,
    ) {
        if referred.is_empty() {
            return;
        }
        // Only a hidden view stands in for a hidden one.
        let internal: FxHashSet<_> =
            (self.dropped.iter().filter(|d| d.3 == 1)).map(|&(h, c, len, _)| (h, c, len)).collect();
        let mut hidden: FxHashSet<(u64, u64, u32)> = FxHashSet::default();
        for c in changed {
            for (i, symbol) in c.object.symbols.iter().enumerate() {
                if symbol.binding() != STB_LOCAL && symbol.visibility() == 2 {
                    let name = c.object.symbol_name(i);
                    hidden.insert((
                        bald_input_name::name_bytes_hash(name),
                        bald_input_name::name_confirm(keys, name),
                        name.len() as u32,
                    ));
                }
            }
        }
        let edited: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
        let placed: FxHashSet<&str> = (shelf.state.iter().flat_map(|s| &s.objects)).map(|o| o.key.as_str()).collect();
        // The record of an object a patch has placed is of what it was.
        let current = |key: &[u8]| {
            std::str::from_utf8(key).is_ok_and(|key| {
                let key = bald_elf_replace_old::stable(key);
                !edited.contains(key.as_str()) && !placed.contains(key.as_str())
            })
        };
        // What a placed object defines now, and how, is in the patches' record.
        let lengths: FxHashSet<u32> = referred.iter().map(|&(_, _, length)| length).collect();
        for object in shelf.state.iter().flat_map(|s| &s.objects).filter(|o| !edited.contains(o.key.as_str())) {
            let names = object.names.iter().filter(|n| n.visibility == 2 && lengths.contains(&(n.name.len() as u32)));
            hidden.extend(names.map(|n| {
                (
                    bald_input_name::name_bytes_hash(&n.name),
                    bald_input_name::name_confirm(keys, &n.name),
                    n.name.len() as u32,
                )
            }));
        }
        let (defined, referenced) =
            (bald_input_types::GsymMeta::DEFINITION_VISIBILITY, bald_input_types::GsymMeta::REFERENCE_VISIBILITY);
        let hides = |m: &bald_input_types::GsymMeta| (m.flags & defined) >> 17 == 2 || (m.flags & referenced) >> 9 == 2;
        for (_, entry) in shelf.loaded.index.iter().filter(|(key, _)| current(key)) {
            hidden.extend(
                entry.meta().iter().filter(|m| hides(m)).map(|m| (m.h, m.c, m.len)).filter(|h| referred.contains(h)),
            );
        }
        referred.retain(|hash| internal.contains(hash) || !hidden.contains(hash));
    }
}

/// Whether a changed object as it is now, another input of the link, an
/// object a patch has placed or a linker script names one of the names
/// with these hashes. A yes can be a collision; a no is certain.
///
/// In a link that exports no definition (`exports` is false), an input
/// that only defines the name, in a section of its own (bit 20 of its
/// record), does not count: nothing refers to that section, the image
/// does not have it, and a full link collects it again whatever the name's
/// visibility is.
fn named_still(
    par: &bald_par::Par,
    hashes: &FxHashSet<(u64, u64, u32)>,
    keys: &bald_input_name::NameHashKeys,
    changed: &[Changed<'_>],
    shelf: &Shelf<'_, '_, '_>,
    (image, exports): (&Image<'_>, bool),
) -> Result<bool, String> {
    let wanted = |name: &[u8]| {
        hashes.contains(&(
            bald_input_name::name_bytes_hash(name),
            bald_input_name::name_confirm(keys, name),
            name.len() as u32,
        ))
    };
    let now = changed.iter().any(|c| {
        let global = |(i, symbol): (usize, &bald_elf_replace_elf::Symbol)| {
            symbol.binding() != STB_LOCAL && wanted(c.object.symbol_name(i))
        };
        c.object.symbols.iter().enumerate().any(global)
    });
    let edited: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let other = |key: &[u8]| {
        std::str::from_utf8(key).is_ok_and(|key| !edited.contains(bald_elf_replace_old::stable(key).as_str()))
    };
    let counts = |m: &bald_input_types::GsymMeta| exports || m.flags & 1 << 20 == 0;
    // An object that changed since is not what the full link's record of it says. (One that patches only added sections to
    // did not change.)
    let objects = || shelf.state.iter().flat_map(|state| &state.objects);
    let newer: FxHashSet<&str> =
        objects().filter(|object| object.present.is_none()).map(|object| object.key.as_str()).collect();
    let recorded = (shelf.loaded.index.iter()).any(|(key, entry)| {
        entry.meta().iter().any(|m| counts(m) && hashes.contains(&(m.h, m.c, m.len)))
            && other(key)
            && !std::str::from_utf8(key).is_ok_and(|key| newer.contains(bald_elf_replace_old::stable(key).as_str()))
    });
    let placed = objects().filter(|object| !edited.contains(object.key.as_str())).any(|object| {
        let spare = object.spare.iter().filter(|_| exports);
        object.undefined.iter().chain(object.names.iter().map(|name| &name.name)).chain(spare).any(|name| wanted(name))
    });
    // Its class and byte order, and its machine.
    let kind = |data: &[u8]| Some((data.get(4..6)?.to_vec(), data.get(18..20)?.to_vec()));
    if now || recorded || placed || shelf.others.script_names(par)?.iter().any(|name| wanted(name)) {
        return Ok(true);
    }
    // A shared library that names it would bind to the definition, or have
    // the link export it. One whose names cannot be read may. A library of
    // another machine is one the link's search passed over.
    for (_, data) in shelf.others.all(par)? {
        let library = data.filter(|data| {
            data.starts_with(b"\x7fELF") && data.get(16..18) == Some(&[3, 0]) && kind(data) == kind(image.elf.data)
        });
        let Some(data) = library else {
            continue;
        };
        let names = bald_elf_replace_elf::Elf::parse(data).and_then(|elf| {
            let table = elf.find(b".dynsym")?;
            Some(elf.symbols(par, table)?.into_iter().any(|symbol| elf.symbol_name(table, symbol).is_none_or(wanted)))
        });
        if names.unwrap_or(true) {
            return Ok(true);
        }
    }
    Ok(false)
}

impl Visibility {
    /// A name a changed object defined hidden, and hides no longer, is
    /// what the image has it only while another object's view hides it
    /// still: a full link gives a name the strictest of its views.
    #[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
    pub fn kept<'s>(
        &self,
        par: &bald_par::Par,
        image: &Image<'_>,
        keys: &bald_input_name::NameHashKeys,
        changed: &[Changed<'_>],
        shelf: &'s Shelf<'_, '_, '_>,
        tables: &OnceCell<Tables<'s>>,
        exports: bool,
    ) -> Result<(), String> {
        // A hidden reference that went counts too, unless the image shows
        // the name's visibility and `prove` has dealt with it.
        let mut referred: FxHashSet<(u64, u64, u32)> =
            self.dropped.iter().filter(|d| matches!(d.3, 1 | 2)).map(|&(h, c, len, _)| (h, c, len)).collect();
        let Some(table) = image.symtab.filter(|_| !self.lost.is_empty() || !referred.is_empty()) else {
            return Ok(());
        };
        let hashes = |name: &[u8]| {
            (bald_input_name::name_bytes_hash(name), bald_input_name::name_confirm(keys, name), name.len() as u32)
        };
        let lengths: FxHashSet<usize> = self.lost.iter().chain(&referred).map(|&(_, _, len)| len as usize).collect();
        use rayon::prelude::*;
        if !referred.is_empty() {
            for &(name, symbol) in image.named_globals(par) {
                if symbol.visibility() != 0 && lengths.contains(&name.len()) {
                    referred.remove(&hashes(name));
                    if referred.is_empty() {
                        break;
                    }
                }
            }
        }
        let wanted: FxHashSet<_> = self.lost.iter().chain(&referred).copied().collect();
        let mut names: FxHashSet<Vec<u8>> = FxHashSet::default();
        // The names a reference hid: each must be hidden still.
        let mut needed: FxHashSet<Vec<u8>> = FxHashSet::default();
        let symbols = image.symbols(par).ok_or("the image symbols are unreadable")?;
        if !wanted.is_empty() {
            // A lost view can require checking the whole output symbol
            // table, including localized definitions. Find matches on the
            // pool, then settle them in symbol order as for a small table.
            let matches = |symbol: &bald_elf_replace_elf::Symbol| {
                if symbol.shndx == u32::from(SHN_UNDEF) {
                    return None;
                }
                let name = image.elf.symbol_name(table, *symbol).unwrap_or_default();
                (lengths.contains(&name.len()) && wanted.contains(&hashes(name))).then_some(name)
            };
            let record = |name: &[u8]| {
                names.insert(name.to_vec());
                if !referred.is_empty() && referred.remove(&hashes(name)) {
                    needed.insert(name.to_vec());
                }
            };
            if symbols.len() < 1 << 16 {
                symbols.iter().filter_map(matches).for_each(record);
            } else {
                let hits: Vec<_> = par.iter(symbols).filter_map(matches).collect();
                hits.into_iter().for_each(record);
            }
        }
        // A name the image does not define was undefined, or defined in a
        // section the link dropped. The view of it that goes, of either,
        // changes nothing while nothing names it still: what does would
        // bind as it is seen without the view, and be exported if defined.
        let found: FxHashSet<_> = names.iter().map(|name| hashes(name)).collect();
        referred.extend(self.lost.iter().filter(|lost| !found.contains(lost)));
        self.hidden_still(&mut referred, keys, changed, shelf);
        if !referred.is_empty() && named_still(par, &referred, keys, changed, shelf, (image, exports))? {
            return Err("a dropped undefined visibility needs a full link".into());
        }
        for c in changed {
            for (i, symbol) in c.object.symbols.iter().enumerate() {
                if symbol.binding() != STB_LOCAL && matches!(symbol.visibility(), 1 | 2) {
                    names.remove(c.object.symbol_name(i));
                }
            }
        }
        if names.is_empty() {
            return Ok(());
        }
        let skip = changed.iter().map(|c| c.object.identity).collect();
        let narrowed = OnceCell::new();
        let views = shelf.asked(par, tables, &narrowed, &names).views(par, &names, &skip);
        let views = views.ok_or("cannot prove what a dropped hidden definition leaves")?;
        // A name only a reference hid, which no other object names, is a
        // `static` of that name: the reference was to nothing.
        let unseen = needed.iter().find(|name| names.contains(*name) && !views.contains_key(*name));
        // A definition a changed object has still, hidden by nothing now,
        // is a global again: exported where the link exports.
        let defined: FxHashSet<&[u8]> = (changed.iter())
            .flat_map(|c| {
                let symbols = c.object.symbols.iter().enumerate();
                let defined = symbols.filter(|(_, s)| s.in_section() && s.binding() != STB_LOCAL);
                defined.map(|(i, _)| c.object.symbol_name(i))
            })
            .collect();
        let defines = |name: &Vec<u8>| defined.contains(name.as_slice());
        let unhidden = names.iter().find(|name| !views.contains_key(*name) && defines(name));
        // Nor is one that leaves the image: a changed object defined it,
        // none does now, and nothing else names it (an instance of a
        // generic an edit used, and the edit after did not).
        let leaves = |name: &&Vec<u8>| {
            !views.contains_key(*name) && !defines(name) && changed.iter().any(|c| c.old.globals.contains_key(*name))
        };
        let unseen = unseen.filter(|name| !leaves(name)).or(unhidden);
        match views.iter().find(|(_, hidden)| !**hidden).map(|(name, _)| name).or(unseen) {
            Some(name) => Err(format!("{} loses the view that hid it", String::from_utf8_lossy(name))),
            None => Ok(()),
        }
    }
}

fn unproved(name: &[u8]) -> String {
    format!("undefined visibility of {} needs a full link", String::from_utf8_lossy(name))
}

/// Settle what [`Visibility::prove`] left: each name must be one an object
/// the patch lays out defines at that visibility, or one of `dead`: only
/// code the link discards names it, and the object given defines it at that
/// visibility in a section the link discards too, so the output holds
/// nothing the reference could hide.
pub fn defined(
    par: &bald_par::Par,
    pending: &[(Vec<u8>, u8)],
    changed: &[Changed<'_>],
    dead: &rustc_hash::FxHashMap<Vec<u8>, &[u8]>,
) -> Result<(), String> {
    let mut wanted: rustc_hash::FxHashMap<&[u8], u8> = pending.iter().map(|(name, v)| (name.as_slice(), *v)).collect();
    let settle = |object: &bald_elf_replace_object::Object<'_>, wanted: &mut rustc_hash::FxHashMap<&[u8], u8>| {
        for (i, symbol) in object.symbols.iter().enumerate() {
            if symbol.binding() != STB_LOCAL
                && symbol.in_section()
                && wanted.get(object.symbol_name(i)).is_some_and(|&v| v == symbol.visibility())
            {
                wanted.remove(object.symbol_name(i));
            }
        }
    };
    for c in changed {
        if wanted.is_empty() {
            return Ok(());
        }
        settle(&c.object, &mut wanted);
    }
    let discarded: Vec<&[u8]> = wanted.keys().filter_map(|name| dead.get(*name).copied()).collect();
    let mut read = FxHashSet::default();
    for data in discarded.into_iter().filter(|data| read.insert(data.as_ptr() as usize)) {
        settle(&bald_elf_replace_object::Object::parse(par, data)?, &mut wanted);
    }
    wanted.keys().next().map_or(Ok(()), |name| Err(unproved(name)))
}

/// Refuse a definition of `defined` (what the patch lays out, and its visibility) that the image lacks and another
/// object, or a reference of one the patch lays out, sees at a stricter visibility: a full link gives a name the
/// strictest of its views, also of those in sections it drops.
pub fn constrained(
    par: &bald_par::Par,
    image: &Image<'_>,
    keys: &bald_input_name::NameHashKeys,
    changed: &[Changed<'_>],
    shelf: &Shelf<'_, '_, '_>,
    mut defined: rustc_hash::FxHashMap<&[u8], u8>,
) -> Result<(), String> {
    use rayon::prelude::*;
    let edited: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let known = image.globals(par, &defined.keys().copied().collect());
    defined.retain(|name, visibility| matches!(visibility, 0 | 3) && !known.contains_key(*name));
    if defined.is_empty() {
        return Ok(());
    }
    let tighter = |view: u32, seen: u8| view != 0 && (seen == 0 || view < u32::from(seen));
    for c in changed {
        for (i, symbol) in c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.binding() != STB_LOCAL) {
            let name = c.object.symbol_name(i);
            if defined.get(name).is_some_and(|&seen| tighter(symbol.visibility().into(), seen)) {
                return Err(unproved(name));
            }
        }
    }
    let hash = |name: &[u8]| {
        (bald_input_name::name_bytes_hash(name), bald_input_name::name_confirm(keys, name), name.len() as u32)
    };
    let hashes: rustc_hash::FxHashMap<_, _> = defined.iter().map(|(name, seen)| (hash(name), (*name, *seen))).collect();
    // The cache's record of an object a patch laid out again is of what it was, and
    // the patches' does not tell how the object sees what it refers to.
    let placed = || shelf.state.iter().flat_map(|s| &s.objects).filter(|object| object.present.is_none());
    if let Some(name) = placed()
        .filter(|object| !edited.contains(object.key.as_str()))
        .flat_map(|object| &object.undefined)
        .find(|name| defined.contains_key(name.as_slice()))
    {
        return Err(unproved(name));
    }
    let stale: FxHashSet<&str> = placed().map(|object| object.key.as_str()).chain(edited).collect();
    let meta = bald_input_types::GsymMeta::DEFINITION_VISIBILITY;
    let reference = bald_input_types::GsymMeta::REFERENCE_VISIBILITY;
    let stricter = |m: &bald_input_types::GsymMeta| {
        let &(name, seen) = hashes.get(&(m.h, m.c, m.len))?;
        let views = [(m.flags & meta) >> 17, (m.flags & reference) >> 9];
        views.into_iter().any(|view| tighter(view, seen)).then_some(name)
    };
    let entries: Vec<_> = shelf.loaded.index.iter().collect();
    let found = par.iter(&entries).find_map_any(|(key, entry)| {
        let name = entry.meta().iter().find_map(stricter)?;
        let key = std::str::from_utf8(key).ok()?;
        (!stale.contains(bald_elf_replace_old::stable(key).as_str())).then_some(name)
    });
    found.map_or(Ok(()), |name| Err(unproved(name)))
}
