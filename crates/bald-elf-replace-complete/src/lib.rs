//! The changed objects a re-placing patch needs besides the relink's own:
//! the unchanged objects that define what the changed ones newly use, where
//! a full link dropped it. And the globals the changed objects may stop
//! defining, which nothing else uses.
use bald_elf_replace::Changed;
use bald_elf_replace_dynsym::imports::NewImport;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::{Shelf, Tables};
use bald_elf_replace_object::Object;
use bald_elf_replace_old::{from_cache, from_state, stable};
use bald_elf_replace_plan::Old;
use bald_elf_replace_state::State;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL, STB_WEAK};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
pub mod gc;
mod sooner;
pub mod template;
mod weak;
use bald_elf_replace_moves::MOST_OBJECTS;
fn lossy(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}
fn tls_runtime(object: &Object<'_>, index: usize) -> bool {
    matches!(object.symbol_name(index), b"__tls_get_addr" | b"_GLOBAL_OFFSET_TABLE_")
        && !(0..object.elf.sections.len()).any(|section| {
            (bald_par::temp_root(|par| object.applied_relocations_of(par, section)).iter())
                .any(|r| r.sym as usize == index)
        })
}
type Missing = (Vec<Vec<u8>>, Vec<(Vec<u8>, bool)>);
fn missing<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    changed: &[Changed<'a>],
    reach: &mut Reach<'a>,
    asked: &FxHashSet<Vec<u8>>,
) -> Missing {
    reach.extend(par, changed);
    let defined = &reach.defined;
    let mut dropped: Vec<Vec<u8>> = (changed.iter())
        .flat_map(|c| c.old.globals.keys())
        .filter(|name| !defined.contains(name.as_slice()))
        .cloned()
        .collect();
    dropped.sort_unstable();
    dropped.dedup();
    let names: FxHashSet<_> =
        reach.references.keys().copied().filter(|name| !defined.contains(name) && !asked.contains(*name)).collect();
    let globals = bald_par::temp_root(|par| image.globals(par, &names));
    let imports = bald_par::temp_root(|par| image.imports(par, &names));
    let mut needed: Vec<_> = names
        .into_iter()
        .filter_map(|name| {
            let weak = reach.references[name];
            ((dropped.binary_search_by(|old| old.as_slice().cmp(name)).is_ok() || !globals.contains_key(name))
                && imports.get(name).is_none_or(|import| import.weak && !weak))
            .then(|| (name.to_vec(), weak))
        })
        .collect();
    needed.sort_unstable();
    (dropped, needed)
}
/// Definitions and references accumulate as `complete` appends objects and
/// reaches more sections of objects already in the image.
#[derive(Default)]
struct Reach<'a> {
    read: usize,
    defined: FxHashSet<&'a [u8]>,
    references: FxHashMap<&'a [u8], bool>,
    /// The globals present objects define in sections the image lacks.
    definers: FxHashMap<&'a [u8], Vec<(usize, usize)>>,
    roots: Vec<Vec<usize>>,
    live: Vec<Vec<bool>>,
}

fn present(c: &Changed<'_>, section: usize) -> bool {
    c.old.present.as_ref().is_some_and(|p| p.contains_key(&section))
}

impl<'a> Reach<'a> {
    fn reference(&mut self, name: &'a [u8], weak: bool, queue: &mut Vec<&'a [u8]>) {
        self.references.entry(name).and_modify(|weak_only| *weak_only &= weak).or_insert_with(|| {
            queue.push(name);
            weak
        });
    }

    fn extend(&mut self, par: &bald_par::Par, changed: &[Changed<'a>]) {
        let start = std::mem::replace(&mut self.read, changed.len());
        self.roots.resize(changed.len(), Vec::new());
        self.live.resize(changed.len(), Vec::new());
        let mut queue = Vec::new();
        for c in changed[start..].iter().filter(|c| c.old.present.is_none()) {
            for (i, symbol) in c.object.symbols.iter().enumerate() {
                if symbol.binding() == STB_LOCAL {
                    continue;
                }
                let name = c.object.symbol_name(i);
                if symbol.in_section() {
                    self.defined.insert(name);
                } else if symbol.shndx == u32::from(SHN_UNDEF) && !name.is_empty() && !tls_runtime(&c.object, i) {
                    self.reference(name, symbol.binding() == STB_WEAK, &mut queue);
                }
            }
        }
        type Read<'a> = (usize, Vec<&'a [u8]>, Vec<(&'a [u8], usize)>);
        let read: Vec<Read<'a>> = (par.iter(&changed[start..]).enumerate())
            .filter(|(_, c)| c.old.present.is_some())
            .map(|(at, c)| {
                let (mut defines, mut absent) = (Vec::new(), Vec::new());
                for (i, symbol) in c.object.symbols.iter().enumerate() {
                    if symbol.binding() == STB_LOCAL || !symbol.in_section() {
                        continue;
                    }
                    let name = c.object.symbol_name(i);
                    defines.push(name);
                    if !present(c, symbol.shndx as usize) {
                        absent.push((name, symbol.shndx as usize));
                    }
                }
                (start + at, defines, absent)
            })
            .collect();
        let mut grown = Vec::new();
        for (at, defines, absent) in read {
            self.defined.extend(defines);
            for (name, section) in absent {
                self.definers.entry(name).or_default().push((at, section));
                if self.references.contains_key(name) && !self.roots[at].contains(&section) {
                    self.roots[at].push(section);
                    grown.push(at);
                }
            }
        }
        self.walk(par, changed, queue, grown);
    }

    fn walk(&mut self, par: &bald_par::Par, changed: &[Changed<'a>], mut queue: Vec<&'a [u8]>, mut grown: Vec<usize>) {
        loop {
            for name in queue.drain(..) {
                for &(at, section) in self.definers.get(name).into_iter().flatten() {
                    if !self.roots[at].contains(&section) {
                        self.roots[at].push(section);
                        grown.push(at);
                    }
                }
            }
            grown.sort_unstable();
            grown.dedup();
            if grown.is_empty() {
                return;
            }
            let roots = &self.roots;
            let walked: Vec<_> = (par.iter(&grown))
                .map_par(|par, &at| {
                    let c = &changed[at];
                    let object = &c.object;
                    let mut sorted = roots[at].clone();
                    sorted.sort_unstable();
                    let live = bald_par::temp_root(|par| {
                        bald_elf_replace_live::live(par, object, sorted, &|i| present(c, i), &|_| true)
                    });
                    let mut found = Vec::new();
                    for section in (0..live.len()).filter(|&i| live[i] && self.live[at].get(i) != Some(&true)) {
                        for rela in object.applied_relocations_of(par, section) {
                            let index = rela.sym as usize;
                            let Some(symbol) = object.symbols.get(index) else {
                                continue;
                            };
                            let name = object.symbol_name(index);
                            if symbol.binding() != STB_LOCAL && symbol.shndx == u32::from(SHN_UNDEF) && !name.is_empty()
                            {
                                found.push((name, symbol.binding() == STB_WEAK));
                            }
                        }
                    }
                    (at, live, found)
                })
                .collect();
            grown.clear();
            for (at, live, found) in walked {
                self.live[at] = live;
                for (name, weak) in found {
                    self.reference(name, weak, &mut queue);
                }
            }
        }
    }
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
    eprintln!(
        "bald: incremental re-place: {} objects changed, {} added from unchanged inputs, {} MB, after {:?}",
        named,
        changed.len() - named,
        bytes >> 20,
        miss
    );
}

/// What [`complete`] finds.
pub struct Completed<'a> {
    /// The relink's changed objects with the unchanged ones their new uses need.
    pub changed: Vec<Changed<'a>>,
    /// The globals they may stop defining.
    pub unused: FxHashSet<Vec<u8>>,
    /// The names they use that no object of the link defines.
    pub wanted: FxHashSet<Vec<u8>>,
}
/// `changed` with the unchanged objects its new uses need, and the globals
/// it may stop defining.
pub fn complete<'a>(
    image: &Image<'_>,
    mut changed: Vec<Changed<'a>>,
    shelf: &'a Shelf<'_, '_, '_>,
    tables: &std::cell::OnceCell<Tables<'a>>,
    unexports: bool,
    gc: &mut gc::Collection<'a>,
) -> Result<Completed<'a>, String> {
    let (loaded, state) = (shelf.loaded, shelf.state);
    sooner::check(image, &changed, shelf)?;
    if let gc::Collection::Archive(selection) = gc {
        let unused = bald_par::temp_root(|par| selection.apply(par, image, shelf, &mut changed))?;
        return Ok(Completed { changed, unused, wanted: FxHashSet::default() });
    }
    bald_par::temp_root(|par| bald_elf_replace_demand::archive::transitions(par, shelf, image, &changed, tables))?;
    // The unchanged objects' symbols, read once, when first needed.
    let mut unused = FxHashSet::default();
    let mut wanted = FxHashSet::default();
    let mut asked: FxHashSet<Vec<u8>> = FxHashSet::default();
    let mut reach = Reach::default();
    bald_par::temp_root(|par| {
        loop {
            let (dropped, needed) = missing(par, image, &changed, &mut reach, &asked);
            let fresh: FxHashSet<Vec<u8>> = (dropped.iter().chain(needed.iter().map(|(n, _)| n)))
                .filter(|name| !asked.contains(*name))
                .cloned()
                .collect();
            if fresh.is_empty() {
                return Ok(Completed { changed, unused, wanted });
            }
            // A patch that rebuilds the dynamic symbol table drops them there.
            let exported = if unexports {
                FxHashSet::default()
            } else {
                bald_par::temp_root(|par| image.exports(par, &dropped.iter().map(Vec::as_slice).collect()))
            };
            if let Some(name) = exported.iter().next() {
                return Err(format!("the image exports {}, which goes", lossy(name)));
            }
            asked.extend(fresh.iter().cloned());
            let keys: FxHashSet<String> = changed.iter().map(|c| c.key.clone()).collect();
            // Names that go which nothing else names, defined or not, are used
            // by nothing: the cache's records say so, with no input read.
            if needed.iter().all(|(name, _)| !fresh.contains(name)) && shelf.named(par, &fresh, &keys).is_empty() {
                unused.extend(fresh);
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
            if !candidates.is_empty()
                && !bald_par::temp_root(|par| shelf.others.dsos(par, &candidates))?.defined.is_empty()
            {
                return Err("archive and DSO providers need command-line resolution".into());
            }
            let mut pulled: Vec<usize> = Vec::new();
            let state_uses = std::cell::OnceCell::new();
            for name in dropped.iter().filter(|name| fresh.contains(*name)) {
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
                if !pulled.contains(&index) {
                    pulled.push(index);
                }
            }
            for (name, weak) in needed.iter().filter(|(name, _)| fresh.contains(name)) {
                if let Some(input) = &seen.incomplete {
                    return Err(format!("{} is newly used, and {input} is unreadable", lossy(name)));
                }
                // No object defines it: a shared library must, which
                // `transitions` finds out with the other binding changes.
                if !weak && !seen.defined.contains_key(name) {
                    wanted.insert(name.clone());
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
                return Ok(Completed { changed, unused, wanted });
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
            let more = pulled.iter().map(|&index| held[index].data.len());
            bald_elf_replace_moves::sooner_bytes((image, loaded), "the edit", (more, &changed))?;
            for index in pulled {
                let held = &held[index];
                let key = stable(&held.key);
                if keys.contains(&key) {
                    continue;
                }
                // Only what the image lacks is added: the rest stays where it is.
                // A member the link did not select is laid out whole.
                let object = Object::parse_in(par, held.data, &shelf.copies)?;
                let old = match state.and_then(|s| from_state(s, &key)) {
                    Some(old) => old,
                    None if held.selected => {
                        from_cache(par, loaded, image, state, &held.key, Some(&object), held.data)?
                    }
                    None => Old::default(),
                };
                changed.push(Changed {
                    key,
                    rekey: None,
                    hash: bald_input_fingerprint::probe_hash(held.data),
                    object,
                    old,
                });
            }
        }
    })
}
/// What [`transitions`] finds.
pub struct Bindings {
    /// No object the image holds uses one of its bound symbols.
    pub bounds_unused: bool,
    /// The imports the patch adds.
    pub imports: Vec<NewImport>,
    /// The imports an earlier patch added that the patch takes out.
    pub unimported: Vec<Vec<u8>>,
}
/// Changes to bindings outside the rewritten objects require a full link.
/// Returns whether no object the image holds uses one of its bound symbols,
/// which `bounds_unused` says the last patch already found (`None` on the
/// first patch of an image).
pub fn transitions<'s>(
    image: &Image<'_>,
    changed: &[Changed<'_>],
    (shelf, tables): (&'s Shelf<'_, '_, '_>, &std::cell::OnceCell<Tables<'s>>),
    wanted: &FxHashSet<Vec<u8>>,
    localizes: bool,
    gc: &gc::Collection<'_>,
) -> Result<Bindings, String> {
    let bounds_unused = shelf.state.map(|s| s.bounds_unused);
    let removable = shelf.state.map_or(&[][..], |s| &s.imports);
    let old_names = changed.iter().flat_map(|c| c.old.globals.keys().map(Vec::as_slice)).collect();
    if bald_par::temp_root(|par| image.globals(par, &old_names))
        .values()
        .any(|s| s.is_some_and(|s| s.kind() == bald_elf_types::STT_GNU_IFUNC))
    {
        return Err("an old indirect function needs a full link".into());
    }
    let mut new = FxHashSet::default();
    let mut visible = FxHashSet::default();
    let mut undefined = FxHashSet::default();
    let mut named = FxHashSet::default();
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        for (i, symbol) in c.object.symbols.iter().enumerate().filter(|(_, s)| s.binding() != STB_LOCAL) {
            let name = c.object.symbol_name(i);
            if symbol.in_section() && !c.old.globals.contains_key(name) {
                new.insert(name.to_vec());
                if matches!(symbol.visibility(), 0 | 3) {
                    visible.insert(name.to_vec());
                }
            } else if symbol.shndx == u32::from(SHN_UNDEF) && !name.is_empty() && !tls_runtime(&c.object, i) {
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
            if symbol.shndx == u32::from(SHN_UNDEF) && symbol.binding() != STB_LOCAL && wanted.contains(name) {
                undefined.insert(name.to_vec());
            }
        }
    }
    named.extend(undefined.iter().cloned());
    let unimported = bald_par::temp_root(|par| {
        bald_elf_replace_imports::prove(par, image, changed, shelf, tables, &named, removable)
    })?;
    weak::copies_still_read(image, changed, &|key, name| previously_named(shelf, key, name))?;
    let known = if new.is_empty() {
        FxHashMap::default()
    } else {
        bald_par::temp_root(|par| image.globals(par, &new.iter().map(Vec::as_slice).collect()))
    };
    // Nor is one an object this patch lays out again or drops defined: rustc
    // moved it to another codegen unit, and a hidden name is local to the
    // image's symbol table, which an LLD link writes.
    let before: FxHashSet<&[u8]> = changed.iter().flat_map(|c| c.old.globals.keys().map(Vec::as_slice)).collect();
    new.retain(|name| !known.contains_key(name) && !before.contains(name.as_slice()));
    if localizes {
        bald_par::temp_root(|par| weak::shadowed(par, image, changed, &new))?;
    }
    visible.retain(|name| new.contains(name));
    if let gc::Collection::Archive(selection) = gc {
        bald_par::temp_root(|par| selection.check_new_definitions(par, &new, changed))?;
    } else {
        bald_par::temp_root(|par| bald_elf_replace_imports::added(par, &new, changed, shelf, tables))?;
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
    let bounds = bald_par::temp_root(|par| image.globals(par, &bounds));
    // Unchanged code bound a name the changed objects newly define to a
    // shared library, or left it undefined; any other use of it is in code
    // the full link dropped.
    let imported = bald_par::temp_root(|par| image.imports(par, &new.iter().map(Vec::as_slice).collect()));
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
    let recorded = || !bald_par::temp_root(|par| shelf.may_use(par, &queried));
    if !queried.is_empty() && !bounds_unused.unwrap_or_else(recorded) {
        let narrowed = std::cell::OnceCell::new();
        let tables = bald_par::temp_root(|par| shelf.asked(par, tables, &narrowed, &queried));
        let skip = changed.iter().map(|c| c.object.identity).collect();
        let used = bald_par::temp_root(|par| tables.references(par, &queried, &skip))
            .ok_or("an unchanged binding input is unreadable")?;
        if let Some(name) = used.iter().find(|n| queried.contains(*n)) {
            return Err(format!("{} is bound in unchanged code", lossy(name)));
        }
    }
    if !new.is_empty()
        && let Some(table) = image.symtab
    {
        for &symbol in bald_par::temp_root(|par| image.symbols(par)).ok_or("the image symbols are unreadable")? {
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
    // A name the image defines needs no import.
    let defined = bald_par::temp_root(|par| image.globals(par, &undefined.iter().map(Vec::as_slice).collect()));
    let copied = bald_par::temp_root(|par| image.copied_imports(par, &undefined.iter().map(Vec::as_slice).collect()))?;
    undefined.retain(|name| !defined.contains_key(name) || copied.contains_key(name) || wanted.contains(name));
    let imports = bald_par::temp_root(|par| image.imports(par, &undefined.iter().map(Vec::as_slice).collect()));
    let mut queried = undefined;
    queried.extend(visible.iter().cloned());
    if queried.is_empty() {
        return Ok(Bindings { bounds_unused: unused, imports: Vec::new(), unimported });
    }
    let dsos = bald_par::temp_root(|par| shelf.others.dsos(par, &queried))?;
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
    if let Some(name) = wanted.iter().find(|name| !imported.iter().any(|import| &import.name == *name)) {
        return Err(format!("{} needs a new strong definition", lossy(name)));
    }
    // A weak reference to a name nothing defines is left to the loader, as
    // a full link leaves it: whatever is loaded with the image may define it.
    let nowhere = |name: &&Vec<u8>| {
        !(resolved.contains(*name) || imports.contains_key(*name) || new.contains(*name) || name.contains(&b'@'))
    };
    let mut unbound: FxHashSet<&[u8]> = queried.iter().filter(nowhere).map(Vec::as_slice).collect();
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
        // Nor is it a name the image has in any form (a hidden definition
        // is a local there).
        let symbols =
            bald_par::temp_root(|par| image.elf.symbols(par, table)).ok_or("the image symbols are unreadable")?;
        let elf = &image.elf;
        let has =
            |symbol: &bald_elf_replace_elf::Symbol| elf.symbol_name(table, *symbol).filter(|n| unbound.contains(n));
        let named: FxHashSet<&[u8]> = bald_par::temp_root(|par| par.iter(&symbols).filter_map(has).collect());
        unbound.retain(|name| !named.contains(name));
        if !unbound.is_empty() && weak::published(image, table, &symbols, changed, &unbound)? {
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
    Ok(Bindings { bounds_unused: unused, imports: imported, unimported })
}

/// Whether the object `key` named `name` in the cached link or as a patch
/// placed it.
fn previously_named(shelf: &bald_elf_replace_inputs::Shelf<'_, '_, '_>, key: &str, name: &[u8]) -> bool {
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
    bald_par::temp_root(|par| bald_elf_replace_old::recorded(par, shelf.loaded, key)).is_some_and(|entry| {
        entry.meta.iter().any(|meta| meta.len as usize == name.len() && meta.h == hash && meta.c == confirm)
    })
}
