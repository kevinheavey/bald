//! Complete the changed object set and identify unused globals.
use bald_elf_replace::Changed;
use bald_elf_replace_admit::warnings::unwarned;
use bald_elf_replace_dynsym::imports::NewImport;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_inputs_tables::Tables;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::{from_cache, from_state, stable};
use bald_elf_replace_plan::Old;
use bald_elf_replace_state::State;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL, STB_WEAK};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::Write as _;
pub mod gc;
pub mod sooner;
use bald_elf_replace_moves::MOST_OBJECTS;
fn lossy(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}
/// What the objects a patch placed and leaves unchanged use: their records
/// are the only account of them where a codegen unit's name changed with
/// the session the patch placed it from, and the full link's tables, which
/// the scan reads, have none.
fn uses_in_state<'s>(state: Option<&'s State>, changed: &FxHashSet<String>) -> FxHashSet<&'s [u8]> {
    let unchanged = state.into_iter().flat_map(|s| &s.objects).filter(|o| !changed.contains(&o.key));
    unchanged.flat_map(|o| &o.undefined).map(Vec::as_slice).collect()
}
/// The `--stats` line of a re-placement: of `changed`, the first `named`
/// are the edit's own objects.
pub fn report(changed: &[Changed<'_>], named: usize, miss: &impl std::fmt::Debug) {
    let bytes: usize = changed.iter().map(|c| c.object.elf.data.len()).sum();
    let _ = writeln!(
        std::io::stderr(),
        "bald: incremental re-place: {} objects changed, {} added from unchanged inputs, {} MB, after {:?}",
        named,
        changed.len() - named,
        bytes >> 20,
        miss
    );
}

pub struct Completed<'a> {
    /// The relink's changed objects with the unchanged ones their new uses need.
    pub changed: sooner::TemplateChecked<'a>,
    /// The globals they may stop defining.
    pub unused: FxHashSet<Vec<u8>>,
    /// The names they use that no object of the link defines.
    pub wanted: Wanted,
    /// The names only sections the patch does not lay out use, each with the
    /// object whose definition of it a full link collects too.
    pub dead: FxHashMap<Vec<u8>, &'a [u8]>,
}
/// Names that a shared library may define.
#[derive(Default)]
pub struct Wanted {
    /// Those that one has to define.
    pub strong: FxHashSet<Vec<u8>>,
    /// Those with weak references only in sections that stay, which are zero otherwise.
    pub weak: FxHashSet<Vec<u8>>,
}
/// Add unchanged objects needed by new references: with `live_only`, those
/// that sections the patch lays out use ([`bald_elf_replace_missing::Reach::live_only`]).
#[expect(clippy::too_many_arguments, reason = "the attempt's inputs, its policy and the Par its work runs on")]
pub fn complete<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    sooner::TemplateChecked(mut changed): sooner::TemplateChecked<'a>,
    shelf: &'a Shelf<'_, '_, '_>,
    tables: &std::cell::OnceCell<Tables<'a>>,
    unexports: bool,
    gc: &mut gc::Collection<'a>,
    live_only: bool,
) -> Result<Completed<'a>, String> {
    let (loaded, state) = (shelf.loaded, shelf.state);
    sooner::check_arrays(par, image, &changed)?;
    if let gc::Collection::Archive(selection) = gc {
        let unused = selection.apply(par, image, shelf, &mut changed)?;
        return Ok(Completed {
            changed: sooner::TemplateChecked(changed),
            unused,
            wanted: Wanted::default(),
            dead: FxHashMap::default(),
        });
    }
    bald_elf_replace_demand::archive::transitions(par, shelf, image, &changed, tables)?;
    // The unchanged objects' symbols, read once, when first needed.
    let mut unused = FxHashSet::default();
    let mut wanted = Wanted::default();
    let mut asked: FxHashSet<Vec<u8>> = FxHashSet::default();
    let mut asked_dead: FxHashSet<Vec<u8>> = FxHashSet::default();
    let mut dead: FxHashMap<Vec<u8>, &'a [u8]> = FxHashMap::default();
    let mut reach = match gc {
        gc::Collection::Unknown if live_only => bald_elf_replace_missing::Reach::live_only(),
        gc::Collection::Unknown | gc::Collection::Direct(_) | gc::Collection::Archive(_) => {
            bald_elf_replace_missing::Reach::default()
        }
    };
    loop {
        let (dropped, needed, moved) =
            bald_elf_replace_missing::missing(par, image, &changed, &mut reach, (&asked, &asked_dead));
        let fresh: FxHashSet<Vec<u8>> = (dropped.iter().chain(needed.iter().map(|(n, ..)| n)).chain(&moved))
            .filter(|name| !asked.contains(*name))
            .cloned()
            .collect();
        if fresh.is_empty() {
            // A live section may have named one since.
            dead.retain(|name, _| !asked.contains(name));
            bald_elf_replace_winners::revived::check(par, image, shelf, &changed, &reach.revived(&changed))?;
            return Ok(Completed { changed: sooner::TemplateChecked(changed), unused, wanted, dead });
        }
        // A patch that rebuilds the dynamic symbol table drops them there.
        let exported = if unexports {
            FxHashSet::default()
        } else {
            image.exports(par, &dropped.iter().map(Vec::as_slice).collect())
        };
        if let Some(name) = exported.iter().next() {
            return Err(format!("the image exports {}, which goes", lossy(name)));
        }
        asked.extend(fresh.iter().cloned());
        let keys: FxHashSet<String> = changed.iter().map(|c| c.key.clone()).collect();
        // Names that go which nothing else names, defined or not, are used
        // by nothing: the cache's records say so, with no input read.
        if needed.iter().all(|(name, ..)| !fresh.contains(name)) && shelf.named(par, &fresh, &keys).is_empty() {
            unused.extend(fresh.into_iter().filter(|name| moved.binary_search(name).is_err()));
            continue;
        }
        let skip: FxHashSet<usize> = changed.iter().map(|c| c.object.identity).collect();
        // Read for these names alone, unless every object's are read already.
        let narrowed = std::cell::OnceCell::new();
        let tables = shelf.asked(par, tables, &narrowed, &fresh);
        let (seen, held) = shelf.scan(par, tables, &fresh, &skip);
        let candidates: FxHashSet<Vec<u8>> =
            seen.defined.iter().filter(|(_, i)| !held[**i].selected).map(|(name, _)| name.clone()).collect();
        if candidates.iter().any(|name| seen.competing.contains(name)) {
            return Err("competing archive providers need command-line resolution".into());
        }
        if !shelf.context.lld() {
            let mut by_member: FxHashMap<usize, FxHashSet<&[u8]>> = FxHashMap::default();
            for name in &candidates {
                by_member.entry(seen.defined[name]).or_default().insert(name);
            }
            if let Some(name) = by_member.into_iter().filter_map(|(i, names)| held[i].unindexed(names)).min() {
                return Err(format!("{} is not in its archive's index, by which GNU ld selects", lossy(name)));
            }
        }
        if !candidates.is_empty() && !shelf.others.dsos(par, &candidates)?.defined.is_empty() {
            return Err("archive and DSO providers need command-line resolution".into());
        }
        // A COMDAT copy whose object drops it is the first other object's
        // from now on, laid out where the name is.
        let mut takes: FxHashMap<usize, FxHashSet<Vec<u8>>> = FxHashMap::default();
        let mut pulled: Vec<usize> = Vec::new();
        let mut inherited: FxHashSet<&[u8]> = FxHashSet::default();
        let placed = |c: &Changed<'_>| c.old.present.is_some() || c.old.was.is_some();
        let any_placed = changed.iter().any(placed);
        let going = moved.iter().chain(&dropped).filter(|name| fresh.contains(*name) && seen.incomplete.is_none());
        let going: Vec<(&[u8], &[usize])> = going
            .map(|name| (name.as_slice(), seen.copies.get(name).map_or(&[][..], Vec::as_slice)))
            .filter(|(_, copies)| any_placed || !copies.is_empty())
            .collect();
        let heirs = bald_elf_replace_winners::heirs(par, image, shelf, &changed, &held, &going);
        for (&(name, _), heir) in going.iter().zip(heirs) {
            let Some(heir) = heir else { continue };
            inherited.insert(name);
            if !heir.changed {
                takes.entry(heir.index).or_default().insert(heir.signature);
                if !pulled.contains(&heir.index) {
                    pulled.push(heir.index);
                }
            } else if placed(&changed[heir.index]) {
                let heir_of = &mut changed[heir.index];
                heir_of.old.takes.insert(heir.signature);
                only_missing(&heir_of.object, &heir_of.old)?;
            }
        }
        for name in moved.iter().filter(|name| fresh.contains(*name) && !inherited.contains(name.as_slice())) {
            if let Some(input) = &seen.incomplete {
                return Err(format!("{} moves to another copy, and {input} is unreadable", lossy(name)));
            }
            // A personality's DW.ref group is a pointer to the routine its
            // name names, alike in every copy, so any copy serves.
            if seen.defined.get(name).is_some_and(|&i| held[i].selected) && !name.starts_with(b"DW.ref.") {
                return Err(format!(
                    "{} moves to another changed copy, and an unchanged one may come first",
                    lossy(name)
                ));
            }
        }
        let state_uses = std::cell::OnceCell::new();
        for name in dropped.iter().filter(|name| fresh.contains(*name) && !inherited.contains(name.as_slice())) {
            if let Some(input) = &seen.incomplete {
                return Err(format!("{} goes, and {input} is unreadable", lossy(name)));
            }
            if seen.defined.get(name).is_some_and(|&i| held[i].selected) {
                return Err(format!("{} goes, and an unchanged definition would replace it", lossy(name)));
            }
            if !seen.used.contains(name)
                && !state_uses.get_or_init(|| uses_in_state(state, &keys)).contains(name.as_slice())
            {
                unused.insert(name.clone());
                continue;
            }
            // Still used: what defines it now takes its place, as rustc moves
            // an item to a new codegen unit.
            let Some(&index) = seen.defined.get(name) else {
                return Err(format!("{} goes, and an unchanged object uses it", lossy(name)));
            };
            // A weak reference does not select an archive member.
            let demanded = || {
                let requests =
                    |c: &Changed<'_>| bald_elf_replace_demand::requests(&c.object).any(|asked| asked == name);
                seen.demanded.contains(name) || changed.iter().any(requests)
            };
            if !held[index].selected && !demanded() {
                return Err(format!("{} goes, and only weak references to it remain", lossy(name)));
            }
            if !pulled.contains(&index) {
                pulled.push(index);
            }
        }
        for (name, weak, live) in needed.iter().filter(|(name, ..)| fresh.contains(name)) {
            if let Some(input) = &seen.incomplete {
                return Err(format!("{} is newly used, and {input} is unreadable", lossy(name)));
            }
            // Only sections the patch does not lay out name it, and an
            // object the link holds defines it: a full link collects that
            // definition again. A live section that names it later asks again.
            if !live && let Some(held) = seen.defined.get(name).map(|&i| &held[i]).filter(|held| held.selected) {
                asked.remove(name);
                asked_dead.insert(name.clone());
                dead.insert(name.clone(), held.data);
                continue;
            }
            // No object defines it: a shared library must, which
            // `transitions` finds out with the other binding changes.
            if !weak && !seen.defined.contains_key(name) {
                wanted.strong.insert(name.clone());
            } else if *weak && *live && seen.defined.get(name).is_none_or(|&i| !held[i].selected) {
                wanted.weak.insert(name.clone());
            }
            // A weak reference does not select an archive member.
            if let Some(&index) = seen.defined.get(name)
                && (held[index].selected || !weak)
                && !pulled.contains(&index)
            {
                pulled.push(index);
            }
        }
        if pulled.is_empty() {
            bald_elf_replace_winners::revived::check(par, image, shelf, &changed, &reach.revived(&changed))?;
            return Ok(Completed { changed: sooner::TemplateChecked(changed), unused, wanted, dead });
        }
        // Past this, laying out what an edit reaches costs more than a full
        // link (scripts/bench-replace-sessions.py measures where).
        if changed.len() + pulled.len() > MOST_OBJECTS {
            return Err(format!(
                "the edit reaches more than {MOST_OBJECTS} objects ({} changed, {} more), \
             which a full link places sooner",
                changed.len(),
                pulled.len()
            ));
        }
        let loads = || pulled.iter().filter(|&&index| !held[index].selected).map(|&index| held[index].data);
        if loads().next().is_some() && !unwarned(loaded, loads) {
            return Err("an archive member the edit loads uses a symbol an input warns of".into());
        }
        let more = pulled.iter().map(|&index| held[index].data);
        bald_elf_replace_moves::sooner_bytes((image, loaded), "the edit", (more, &changed))?;
        for index in pulled {
            let (held, takes) = (&held[index], takes.remove(&index).unwrap_or_default());
            let key = stable(&held.key);
            if keys.contains(&key) {
                continue;
            }
            // Only what the image lacks is added: the rest stays where it is.
            // A member the link did not select is laid out whole.
            let object = Object::parse_in(par, held.data, &shelf.copies)?;
            let mut old = match state.and_then(|s| from_state(s, &key)) {
                Some(old) => old,
                None if held.selected => from_cache(par, loaded, image, state, &held.key, Some(&object), held.data)?,
                None => Old::default(),
            };
            old.takes = takes;
            only_missing(&object, &old)?;
            if held.selected {
                bald_elf_replace_old::note_zeroed(par, loaded, &held.key, &mut old);
            }
            changed.push(Changed { key, hash: bald_input_fingerprint::probe_hash(held.data), object, old });
        }
    }
}
/// Fail where the image has a group that `old.takes` would add. Its definitions
/// lost to one outside any group, and stay where they are: a patch adds
/// sections to an unchanged object, and gives no name to those it has.
fn only_missing(object: &Object<'_>, old: &Old) -> Result<(), String> {
    let Some(placed) = old.present.as_ref().or(old.was.as_ref()).filter(|_| !old.takes.is_empty()) else {
        return Ok(());
    };
    let there = (object.groups.iter())
        .find(|group| old.takes.contains(group.signature) && group.members.iter().any(|i| placed.contains_key(i)));
    match there {
        Some(group) => Err(format!("{} goes, and an unchanged definition would replace it", lossy(group.signature))),
        None => Ok(()),
    }
}
/// What [`transitions`] finds.
pub struct Bindings {
    /// No object the image holds uses one of its bound symbols.
    pub bounds_unused: bool,
    /// The imports the patch adds.
    pub imports: Vec<NewImport>,
    /// The imports an earlier patch added that the patch takes out.
    pub unimported: Vec<Vec<u8>>,
    /// The ends of the text, data and BSS ranges that the image exports, in
    /// order.
    pub exported_bounds: Vec<Vec<u8>>,
}
/// Changes to bindings outside the rewritten objects require a full link.
/// Returns whether no object the image holds uses one of its bound symbols,
/// which `bounds_unused` says the last patch already found (`None` on the
/// first patch of an image).
pub fn transitions<'s>(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'_>],
    (shelf, tables): (&'s Shelf<'_, '_, '_>, &std::cell::OnceCell<Tables<'s>>),
    Wanted { strong: wanted, weak: hoped }: &Wanted,
    localizes: bool,
    gc: &gc::Collection<'_>,
) -> Result<Bindings, String> {
    let bounds_unused = shelf.state.map(|s| s.bounds_unused);
    let patched = shelf.state.map_or(&[][..], |s| &s.imports);
    let old_names = changed.iter().flat_map(|c| c.old.globals.keys().map(Vec::as_slice)).collect();
    if image.globals(par, &old_names).values().any(|s| s.is_some_and(|s| s.kind() == bald_elf_types::STT_GNU_IFUNC)) {
        return Err("an old indirect function needs a full link".into());
    }
    let mut new = FxHashSet::default();
    let mut strong = FxHashSet::default();
    let mut visible = FxHashSet::default();
    let mut undefined = FxHashSet::default();
    let mut named = FxHashSet::default();
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        for (i, symbol) in c.object.symbols.iter().enumerate().filter(|(_, s)| s.binding() != STB_LOCAL) {
            let name = c.object.symbol_name(i);
            if symbol.in_section() && !c.old.globals.contains_key(name) {
                new.insert(name.to_vec());
                if symbol.binding() != STB_WEAK {
                    strong.insert(name.to_vec());
                }
                if matches!(symbol.visibility(), 0 | 3) {
                    visible.insert(name.to_vec());
                }
            } else if symbol.shndx == u32::from(SHN_UNDEF)
                && !name.is_empty()
                && !bald_elf_replace_missing::tls_runtime(par, image, &c.object, i)
            {
                undefined.insert(name.to_vec());
            } else if symbol.shndx == u32::from(SHN_UNDEF) && !name.is_empty() {
                // Named, though the access that named it was relaxed away:
                // the image imports it for that, as a full link would.
                named.insert(name.to_vec());
            }
        }
    }
    // A section a patch adds to an object the image has (a function the
    // full link collected, now used) may call into a shared library the
    // image does not import yet.
    for c in changed.iter().filter(|c| c.old.present.is_some()) {
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            let name = c.object.symbol_name(i);
            if symbol.shndx == u32::from(SHN_UNDEF)
                && symbol.binding() != STB_LOCAL
                && (wanted.contains(name) || hoped.contains(name))
            {
                undefined.insert(name.to_vec());
            }
        }
    }
    named.extend(undefined.iter().cloned());
    let unimported = bald_elf_replace_imports::prove(par, image, changed, shelf, tables, &named, patched)?;
    let named_before = |key: &str, name: &[u8]| previously_named(par, shelf, key, name);
    let others = |name: &[u8]| bald_elf_replace_weak::read_directly(par, image, shelf, changed, name);
    bald_elf_replace_weak::copies_still_read(par, image, changed, &named_before, &others)?;
    if image.dynsym.is_some() {
        for c in changed.iter().filter(|c| c.old.present.is_none()) {
            let global = |(_, s): &(usize, &bald_elf_replace_elf::Symbol)| s.binding() != STB_LOCAL && s.in_section();
            let defined = c.object.symbols.iter().enumerate().filter(global).map(|(i, _)| c.object.symbol_name(i));
            if shelf.uncovers_common(par, &c.key, &defined.collect()) {
                return Err(format!("{} no longer defines a name another object has as a COMMON", c.key));
            }
        }
    }
    let known = if new.is_empty() {
        FxHashMap::default()
    } else {
        image.globals(par, &new.iter().map(Vec::as_slice).collect())
    };
    // A shared library's variable the image copies takes a definition of
    // its name, even a weak one, only from a full link.
    if let Some(name) = image.copied_names(par)?.into_iter().find(|name| known.contains_key(*name)) {
        return Err(format!("{} is a shared library's, which the image copies", lossy(name)));
    }
    // Nor is one an object this patch lays out again or drops defined: rustc
    // moved it to another codegen unit, and a hidden name is local to the
    // image's symbol table, which an LLD link writes.
    let before: FxHashSet<&[u8]> = changed.iter().flat_map(|c| c.old.globals.keys().map(Vec::as_slice)).collect();
    let had = |name: &[u8]| known.contains_key(name) || before.contains(name);
    bald_elf_replace_imports::doubled(par, &strong, changed, shelf, &had)?;
    new.retain(|name| !had(name));
    if localizes {
        bald_elf_replace_weak::shadowed(par, image, changed, &new)?;
    }
    visible.retain(|name| new.contains(name));
    strong.retain(|name| new.contains(name));
    if let gc::Collection::Archive(selection) = gc {
        bald_elf_replace_imports::duplicated(par, &strong, changed, shelf)?;
        selection.check_new_definitions(par, &new, changed)?;
    } else {
        bald_elf_replace_imports::added(par, (&new, &strong), changed, shelf, tables)?;
    }
    let bounds: FxHashSet<&[u8]> = [
        b"_edata".as_slice(),
        b"edata",
        b"_end",
        b"end",
        b"etext",
        b"_etext",
        b"__etext",
        b"__bss_start",
        b"__data_start",
        // A RISC-V link's.
        b"__DATA_BEGIN__",
        b"__SDATA_BEGIN__",
        b"__BSS_END__",
    ]
    .into_iter()
    .collect();
    let bounds = image.globals(par, &bounds);
    // Unchanged code bound a name the changed objects newly define to a
    // shared library, or left it undefined; any other use of it is in code
    // the full link dropped.
    let imported = image.imports(par, &new.iter().map(Vec::as_slice).collect());
    if let Some(name) = imported.keys().next() {
        return Err(format!("{} is bound in unchanged code", lossy(name)));
    }
    let queried: FxHashSet<Vec<u8>> = bounds.keys().cloned().collect();
    // Reading every unchanged input's symbols for this is slow. Once a patch
    // has, only the objects patches change can come to use a bound symbol,
    // and each patch looks at its own.
    let unused = !changed.iter().any(|c| {
        (c.object.symbols.iter().enumerate())
            .any(|(i, s)| s.shndx == u32::from(SHN_UNDEF) && queried.contains(c.object.symbol_name(i)))
    });
    // On the first patch every object is one the cache recorded, with the
    // hashes of the names it uses, and which of them it defines itself: an
    // object's own `__data_start` is no use of the linker's.
    let recorded = || !shelf.may_use(par, &queried);
    if !queried.is_empty() && !bounds_unused.unwrap_or_else(recorded) {
        let narrowed = std::cell::OnceCell::new();
        let tables = shelf.asked(par, tables, &narrowed, &queried);
        let skip = changed.iter().map(|c| c.object.identity).collect();
        let used = tables.references(par, &queried, &skip).ok_or("an unchanged binding input is unreadable")?;
        if let Some(name) = used.iter().find(|n| queried.contains(*n)) {
            return Err(format!("{} is bound in unchanged code", lossy(name)));
        }
    }
    if !new.is_empty()
        && let Some(table) = image.symtab
    {
        for &symbol in image.symbols(par).ok_or("the image symbols are unreadable")? {
            if symbol.shndx == u32::from(SHN_UNDEF)
                && let Some(name) = image.elf.symbol_name(table, symbol)
                && new.contains(name)
                && !(symbol.binding() == STB_WEAK
                    && matches!(gc, gc::Collection::Archive(selection) if selection.rebound().get(name) == Some(&bald_elf_replace_plan::WeakBinding::Defined)))
            {
                return Err(format!("{} previously resolved to undefined", lossy(name)));
            }
        }
    }
    // One whose definition goes with the edit does, if only weak references
    // remain: a full link leaves them to the loader.
    let gone = |name: &&Vec<u8>| {
        let defines = |c: &Changed<'_>| {
            let defined =
                |s: &bald_elf_replace_elf::Symbol| s.binding() != STB_LOCAL && s.shndx != u32::from(SHN_UNDEF);
            (c.object.symbols.iter().enumerate()).any(|(i, s)| defined(s) && c.object.symbol_name(i) == name.as_slice())
        };
        before.contains(name.as_slice()) && !changed.iter().any(defines)
    };
    if image.dynsym.is_some()
        && let Some(name) = undefined.iter().filter(gone).min()
    {
        return Err(format!("{} goes, and a weak reference to it remains", lossy(name)));
    }
    // A name the image defines needs no import.
    let defined = image.globals(par, &undefined.iter().map(Vec::as_slice).collect());
    let copied = image.copied_imports(par, &undefined.iter().map(Vec::as_slice).collect())?;
    undefined.retain(|name| !defined.contains_key(name) || copied.contains_key(name) || wanted.contains(name));
    let imports = image.imports(par, &undefined.iter().map(Vec::as_slice).collect());
    // What a program exports, a library can read that the link never saw, such
    // as a plugin. An object's own `end` has a type, the linker's none.
    let ends = bald_elf_replace_plan::DATA_ENDS.into_iter().chain(bald_elf_replace_plan::TEXT_ENDS).collect();
    let mut exported_bounds: Vec<_> = image.exports(par, &ends).into_iter().collect();
    exported_bounds.retain(|name| {
        let symbol = bounds.get(name).copied().flatten();
        symbol.is_none_or(|symbol| symbol.kind() == bald_elf_types::STT_NOTYPE)
    });
    exported_bounds.sort_unstable();
    let mut queried = undefined;
    queried.extend(visible.iter().cloned());
    if queried.is_empty() {
        return Ok(Bindings { bounds_unused: unused, imports: Vec::new(), unimported, exported_bounds });
    }
    let dsos = shelf.others.dsos(par, &queried)?;
    let strong = |name: &[u8]| {
        changed.iter().filter(|c| c.old.present.is_none() || wanted.contains(name)).any(|c| {
            (c.object.symbols.iter().enumerate()).any(|(i, s)| {
                s.shndx == u32::from(SHN_UNDEF) && s.binding() != STB_WEAK && c.object.symbol_name(i) == name
            })
        })
    };
    // A section a patch adds to an object the image has (a hidden function
    // the full link collected, now used) defines a name of its own: a full
    // link binds to it, not to a shared library that defines it too.
    let here: FxHashSet<&[u8]> = (changed.iter().filter(|c| c.old.present.is_some()))
        .flat_map(|c| {
            (c.object.symbols.iter().enumerate())
                .filter(|(_, s)| s.binding() != STB_LOCAL && s.in_section())
                .map(|(i, _)| c.object.symbol_name(i))
        })
        .collect();
    let mut imported = Vec::new();
    for name in &visible {
        if dsos.undefined.contains(name) {
            return Err(format!("the image would export {} to a shared library", lossy(name)));
        }
    }
    let mut resolved = FxHashSet::default();
    for (name, version) in dsos.defined {
        resolved.insert(name.clone());
        if visible.contains(&name) {
            return Err(format!("the image would export {} over a shared-library definition", lossy(&name)));
        }
        let alternatives = dsos.alternatives.get(&name);
        if let Some(import) = imports.get(&name) {
            // The image shows which library's version an import it has is
            // bound to, where several define the name.
            let bound = image.import_version(import.index)?;
            let other = || alternatives.is_some_and(|all| all.iter().any(|version| version.as_deref() == bound));
            if bound != version.as_deref() && !other() {
                return Err(format!("{} would bind to a different default version", lossy(&name)));
            }
        } else if queried.contains(&name) && !new.contains(&name) && !here.contains(name.as_slice()) {
            if alternatives.is_some() {
                return Err(format!("{} has competing shared-library default versions", lossy(&name)));
            }
            // The patch adds the import, as a full link would have it.
            let definers = dsos.definers.get(&name).filter(|_| !name.contains(&b'@'));
            let definers = definers.ok_or_else(|| format!("{} would need a new versioned import", lossy(&name)))?;
            imported.push(NewImport {
                weak: !strong(&name),
                kind: definers.first().map_or(0, |&(_, kind)| kind),
                libraries: definers.iter().map(|(library, _)| library.clone()).collect(),
                name,
                version,
            });
        }
    }
    // A strong import that nothing bound stands where a library still defines it, as for libstdc++'s
    // `ios_base_library_init`, which every object with <iostream> names and none uses.
    let stands = |name: &Vec<u8>| resolved.contains(name) && imports.get(name).is_some_and(|import| !import.weak);
    let made = |name: &Vec<u8>| imported.iter().any(|import| &import.name == name);
    if let Some(name) = wanted.iter().find(|name| !made(name) && !stands(name)) {
        return Err(format!("{} needs a new strong definition", lossy(name)));
    }
    // A strong reference makes the import a strong one also where the link collects its section.
    let keys = changed.iter().map(|c| c.key.as_str()).collect();
    let weakly = imported.iter().filter(|import| import.weak).map(|import| import.name.as_slice()).collect();
    if let Some(name) = shelf.demanded_strongly(par, &weakly, &keys) {
        return Err(format!("{} is a new weak import, to which another section refers strongly", lossy(name)));
    }
    // A weak reference to a name nothing defines is left to the loader, as
    // a full link leaves it: whatever is loaded with the image may define it.
    let nowhere = |name: &&Vec<u8>| {
        !(resolved.contains(*name) || imports.contains_key(*name) || new.contains(*name) || name.contains(&b'@'))
    };
    let mut unbound: FxHashSet<&[u8]> = queried.iter().filter(nowhere).map(Vec::as_slice).collect();
    // A strong reference to it in a section that the link collects is no error by itself, but it makes one of a weak
    // reference in a section that the link keeps.
    let hopes: FxHashSet<&[u8]> = unbound.iter().copied().filter(|name| hoped.contains(*name)).collect();
    if !hopes.is_empty()
        && let Some(name) =
            hopes.iter().copied().find(|name| strong(name)).or_else(|| shelf.demanded_strongly(par, &hopes, &keys))
    {
        return Err(format!("nothing defines {}, to which another section refers strongly", lossy(name)));
    }
    unbound.retain(|name| !strong(name));
    for c in changed {
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            // Hidden, it is the link's own to leave at zero; defined by an
            // object the patch lays out, it is bound there.
            if symbol.in_section() || (symbol.shndx == u32::from(SHN_UNDEF) && symbol.visibility() != 0) {
                unbound.remove(c.object.symbol_name(i));
            }
        }
    }
    if let Some(table) = image.symtab.filter(|_| !unbound.is_empty() && image.dynsym.is_some()) {
        // Nor is it a name the image already binds to zero. One it holds as
        // a local is another object's own, or a hidden definition's.
        let symbols = image.elf.symbols(par, table).ok_or("the image symbols are unreadable")?;
        let elf = &image.elf;
        let has =
            |symbol: &bald_elf_replace_elf::Symbol| elf.symbol_name(table, *symbol).filter(|n| unbound.contains(n));
        if let Some(name) = par.iter(&symbols).filter(|s| s.in_section()).filter_map(has).min() {
            return Err(format!("{} is a local of the image, and a weak reference to it is new", lossy(name)));
        }
        let named: FxHashSet<&[u8]> = par.iter(&symbols).filter_map(has).collect();
        unbound.retain(|name| !named.contains(name));
        if let Some(name) = unbound.iter().filter(|name| bald_elf_reserved_symbols::may_define(name)).min() {
            return Err(format!("the link may define {}, and a weak reference to it is new", lossy(name)));
        }
        if !unbound.is_empty() && bald_elf_replace_weak::published(par, image, table, &symbols, changed, &unbound)? {
            let weak = |name: &[u8]| NewImport {
                name: name.to_vec(),
                version: None,
                weak: true,
                kind: 0,
                libraries: Vec::new(),
            };
            imported.extend(unbound.into_iter().map(weak));
        }
    }
    imported.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(Bindings { bounds_unused: unused, imports: imported, unimported, exported_bounds })
}

/// Whether the object `key` named `name` in the cached link or as a patch
/// placed it.
fn previously_named(
    par: &bald_par::Par,
    shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>,
    key: &str,
    name: &[u8],
) -> bool {
    if let Some(record) = shelf.state.and_then(|s| s.objects.iter().find(|o| o.key == key)) {
        return record
            .undefined
            .iter()
            .chain(record.names.iter().map(|n| &n.name))
            .chain(&record.spare)
            .any(|old| old == name);
    }
    let hash = bald_input_name::name_bytes_hash(name);
    let confirm = bald_input_name::name_confirm(shelf.keys, name);
    // `key` is the stable form, a codegen unit's session dropped.
    bald_elf_replace_old::recorded(par, shelf.loaded, key).is_some_and(|entry| {
        entry.meta().iter().any(|meta| meta.len as usize == name.len() && meta.h == hash && meta.c == confirm)
    })
}
