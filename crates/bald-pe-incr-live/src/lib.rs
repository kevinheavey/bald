#![forbid(unsafe_code)]
//! Section GC in a PE patch. The changed objects are reduced to the sections
//! that a full link's collection could keep, and are then laid out as those
//! of a link that collects nothing.
//!
//! Roots are what a full link has as roots in these objects, and every
//! definition that something outside the patch may use. The walk follows the
//! edges of `bald_pe_section_gc`. Where it reaches a definition the image
//! left out, the unchanged object that has it joins the patch. Sections of
//! other objects that only the old contents reached stay: nothing can tell
//! them from sections still in use, and they do no harm, but for entries of
//! tables (`tables`).
pub mod record;
mod tables;
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, Symbol};
use bald_pe_comdat::{Comdat, association_owner};
use bald_pe_incr_collected::Row;
use bald_pe_incr_live_users::source::Input;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;

/// The changed objects, each with its index in the state.
pub type Objects<'a> = Vec<(usize, CoffObject<'a>)>;

/// A hidden symbol's section: IMAGE_SYM_DEBUG, which no relocation resolves.
const NOWHERE: i32 = -2;

fn external_definition(symbol: &Symbol) -> Option<usize> {
    let section = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
    (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL).then_some(section)
}

fn undefined(symbol: &Symbol) -> bool {
    symbol.section_number == 0 && symbol.value == 0 && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
}

/// An object's facts, by its place in the patch.
struct Facts {
    roles: Vec<Option<Comdat>>,
    children: FxHashMap<usize, Vec<usize>>,
    /// Each named symbol's key, 0 for others.
    keys: Vec<u128>,
    live: Vec<bool>,
    /// The symbols that relocations of live sections name.
    wanted: Vec<bool>,
}

/// Where objects define each name: (object by its place in the patch, and
/// the section or symbol).
type Definers = FxHashMap<u128, Vec<(usize, usize)>>;

struct Walk<'w, 'o> {
    state: &'w State<'w>,
    objects: &'w [(usize, CoffObject<'o>)],
    facts: Vec<Facts>,
    definers: Definers,
    /// The weak externals of names that nothing in the patch defines.
    weak: Definers,
    visited: FxHashSet<u128>,
    work: Vec<(usize, usize)>,
    /// Weak externals to follow: (object, symbol).
    wants: Vec<(usize, usize)>,
    /// Objects outside the patch with a definition it needs.
    demand: BTreeSet<u32>,
}

/// Whether the image has `key` from an object the patch leaves as it is.
fn held_outside(state: &State<'_>, key: u128) -> bool {
    matches!(state.resolve_key(key), Some(Resolved::Defined { rva, .. })
        if state.owner_of(rva).is_some_and(|owner| !state.in_patch.contains(&owner)))
}

fn resolves(state: &State<'_>, key: u128) -> bool {
    state.resolve_key(key).is_some_and(|found| found != Resolved::Gone)
}

fn importable(state: &State<'_>, key: u128) -> bool {
    state.importable.names.binary_search_by_key(&key, |entry| entry.0).is_ok()
}

impl Walk<'_, '_> {
    fn section(&mut self, at: usize, section: usize) {
        let object = &self.objects[at].1;
        if object.is_droppable_section(section) || object.sections.len() <= section {
            return;
        }
        // A copy the image has from another object: that one is meant.
        if let Some(leader) = association_owner(&self.facts[at].roles, section)
            && let Some(Comdat::Leader { key, .. }) = self.facts[at].roles[leader]
            && held_outside(self.state, name_key(key.name(object)))
        {
            return;
        }
        if !std::mem::replace(&mut self.facts[at].live[section], true) {
            self.work.push((at, section));
        }
    }

    fn name(&mut self, key: u128, name: &[u8]) {
        if !self.visited.insert(key) || held_outside(self.state, key) {
            return;
        }
        let row = (self.state.collected.as_ref()).and_then(|table| table.get(key));
        let outside = row.map(|row| row.owner).filter(|&owner| !self.state.in_patch.contains(&(owner as usize)));
        if let Some(definers) = self.definers.get(&key).cloned() {
            // A full link keeps the first object's copy.
            let first = definers.iter().map(|&(at, _)| self.objects[at].0).min();
            self.demand.extend(outside.filter(|&owner| first.is_some_and(|first| (owner as usize) < first)));
            for (at, section) in definers {
                self.section(at, section);
            }
        } else if let Some(at) =
            self.first_weak(key).filter(|&(at, _)| outside.is_none_or(|owner| owner as usize > self.objects[at].0))
        {
            // The first default binds the name for every object.
            self.wants.push(at);
        } else if !resolves(self.state, key) {
            if let Some(owner) = outside {
                self.demand.insert(owner);
            } else if !importable(self.state, key)
                && let Some(plain) = name.strip_prefix(b"__imp_")
            {
                self.name(name_key(plain), plain);
            }
        }
    }

    fn first_weak(&self, key: u128) -> Option<(usize, usize)> {
        self.weak.get(&key)?.iter().copied().min_by_key(|&(at, _)| self.objects[at].0)
    }

    fn symbol(&mut self, at: usize, index: usize) -> Result<(), String> {
        let object = &self.objects[at].1;
        let mut index = index;
        // A chain of weak fallbacks is no longer than the symbol table.
        for _ in 0..=object.symbols.len() {
            let symbol = object.symbols.get(index).ok_or_else(|| format!("{}: a bad relocation", object.name))?;
            if let Some(wanted) = self.facts[at].wanted.get_mut(index)
                && std::mem::replace(wanted, true)
            {
                return Ok(());
            }
            let named = matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL);
            if named {
                self.name(self.facts[at].keys[index], object.symbol_name(&symbol));
            } else if let Some(section) = usize::try_from(symbol.section_number).ok().and_then(|n| n.checked_sub(1)) {
                if section >= object.sections.len() {
                    return Err(format!("{}: a relocation names a missing section", object.name));
                }
                let leader = association_owner(&self.facts[at].roles, section);
                if let Some(Comdat::Leader { key, .. }) = leader.and_then(|leader| self.facts[at].roles[leader]) {
                    let key = key.name(object);
                    self.name(name_key(key), key);
                }
                self.section(at, section);
            }
            let id = bald_coff_types::SymbolId::try_from_usize(index);
            match id.filter(|_| symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL) {
                Some(id) => match object.weak_fallback_index(id) {
                    Some(fallback) => index = fallback.index(),
                    None => return Ok(()),
                },
                None => return Ok(()),
            }
        }
        Ok(())
    }

    fn drain(&mut self) -> Result<(), String> {
        loop {
            while let Some((at, symbol)) = self.wants.pop() {
                self.symbol(at, symbol)?;
            }
            let Some((at, section)) = self.work.pop() else { return Ok(()) };
            for child in self.facts[at].children.get(&section).cloned().unwrap_or_default() {
                self.section(at, child);
            }
            let objects = self.objects;
            for relocation in objects[at].1.relocs(section) {
                self.symbol(at, relocation.symbol.index())?;
            }
        }
    }

    /// Whether the definition `key` of a patched object must be kept whatever
    /// the patch's own objects refer to.
    fn root(&self, key: u128) -> bool {
        resolves(self.state, key)
            && (!self.state.movable(key)
                || self.state.moved.contains_key(&key)
                || self.state.roots.as_ref().is_some_and(|roots| roots.for_key(key).next().is_some()))
    }

    fn roots(&mut self, gnu_ld: bool) {
        // GNU ld's personalities have a root only in a link by LLD's rules,
        // which costs little to keep in both.
        const FIXED: [&[u8]; 10] = [
            b"_tls_used",
            b"__tls_used",
            b"_load_config_used",
            b"__load_config_used",
            b"__gxx_personality_v0",
            b"__gcc_personality_v0",
            b"rust_eh_personality",
            b"___gxx_personality_v0",
            b"___gcc_personality_v0",
            b"_rust_eh_personality",
        ];
        // Every definition is an export, a new one as well.
        let exports_all = self.state.new_names.exports_all;
        for at in 0..self.objects.len() {
            let object = &self.objects[at].1;
            for section in 0..object.sections.len() {
                let kept = if gnu_ld {
                    let name = object.section_name_at(section);
                    // `__start_NAME` keeps a section NAME, which the patch need not know.
                    bald_pe_gnu_reach::keep::section(name, false)
                        || name.starts_with(b".idata")
                        || !name.starts_with(b".")
                } else {
                    self.facts[at].roles[section].is_none()
                };
                if kept {
                    self.section(at, section);
                }
            }
            let directs = [DirectiveOption::Export, DirectiveOption::Include]
                .into_iter()
                .any(|option| object.directive_values(option).next().is_some());
            for (index, symbol) in object.symbols.iter().enumerate() {
                let key = self.facts[at].keys[index];
                let defines = external_definition(&symbol).is_some()
                    || symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL && self.weak.contains_key(&key);
                if defines && (directs || exports_all || self.root(key) || FIXED.contains(&object.symbol_name(&symbol)))
                {
                    self.name(key, object.symbol_name(&symbol));
                }
            }
        }
    }
}

fn facts(object: &CoffObject<'_>) -> Result<Facts, String> {
    let roles = bald_pe_comdat::comdat_info(object).map_err(|error| error.to_string())?;
    let mut children: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
    for (section, role) in roles.iter().enumerate() {
        if let Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) = role {
            children.entry(parent.index()).or_default().push(section);
        }
    }
    let key = |symbol: Symbol| match symbol.storage_class {
        IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL => name_key(object.symbol_name(&symbol)),
        _ => 0,
    };
    Ok(Facts {
        children,
        keys: object.symbols.iter().map(key).collect(),
        live: vec![false; roles.len()],
        wanted: vec![false; object.symbols.len()],
        roles,
    })
}

/// What `reduce` found for one object: the sections to leave out, and the
/// symbols to hide.
type Reduction = (Vec<usize>, Vec<usize>);

/// Reduce `objects` to what a full link could keep of them and note what
/// they no longer have in the image, or say which unchanged objects must join
/// the patch first. Nothing is changed then.
pub fn reduce(
    par: &bald_par::Par,
    state: &mut State<'_>,
    objects: &mut Objects<'_>,
    gnu_ld: bool,
) -> Result<Vec<Input>, String> {
    if state.collected.is_none() {
        return Ok(Vec::new());
    }
    let (reductions, rows, entries) = {
        let facts = objects.iter().map(|(_, object)| facts(object)).collect::<Result<Vec<_>, _>>()?;
        for ((index, object), facts) in objects.iter().zip(&facts) {
            // By the object as it is, as the full link numbered them.
            let _ = state
                .section_keys
                .get(*index, object.data, || bald_pe_incr_model::keys::section_keys(par, object, &facts.roles));
        }
        let (mut definers, mut weak) = (Definers::default(), Definers::default());
        for (at, ((_, object), facts)) in objects.iter().zip(&facts).enumerate() {
            for (index, (symbol, &key)) in object.symbols.iter().zip(&facts.keys).enumerate() {
                if let Some(section) = external_definition(&symbol).filter(|&si| si < object.sections.len()) {
                    definers.entry(key).or_default().push((at, section));
                } else if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                    weak.entry(key).or_default().push((at, index));
                }
            }
        }
        weak.retain(|&key, _| !definers.contains_key(&key) && !held_outside(state, key));
        let mut walk = Walk {
            state,
            objects,
            facts,
            definers,
            weak,
            visited: Default::default(),
            work: Vec::new(),
            wants: Vec::new(),
            demand: BTreeSet::new(),
        };
        walk.roots(gnu_ld);
        walk.drain()?;
        if !walk.demand.is_empty() {
            let sources = walk.demand.iter().map(|&owner| Input::recorded(walk.state, owner));
            return sources
                .collect::<Option<_>>()
                .ok_or_else(|| "a collected definition has no recorded source".into());
        }
        tables::keep_their_users(walk.state, &walk.visited)?;
        let entries: Vec<u32> = (walk.objects.iter().zip(&walk.facts))
            .filter(|((_, object), facts)| tables::entry(object, &facts.roles, gnu_ld, |section| facts.live[section]))
            .map(|((index, _), _)| *index as u32)
            .collect();
        (walk.reductions()?, walk.rows()?, entries)
    };
    if let Some(table) = &mut state.collected {
        for (key, row) in rows {
            table.set(key, row);
        }
        let hidden = objects.iter().zip(&reductions).flat_map(|((index, object), (_, symbols))| {
            (symbols.iter().map(|&at| object.symbols.at(at)).filter(undefined))
                .map(|symbol| (name_key(object.symbol_name(&symbol)), *index as u32))
        });
        table.refer(|object| state.in_patch.contains(&(object as usize)), hidden);
        table.enter(|object| state.in_patch.contains(&(object as usize)), entries);
    }
    for ((_, object), (sections, symbols)) in objects.iter_mut().zip(reductions) {
        if sections.is_empty() && symbols.is_empty() {
            continue;
        }
        // Parsed again: an object notes other facts of its symbols when first asked.
        let mut reduced = CoffObject::parse(std::mem::take(&mut object.name), object.data)
            .map_err(|_| "a changed object no longer parses".to_owned())?;
        reduced.origin = object.origin;
        reduced.selected_comdats.resize(reduced.sections.len(), None);
        for section in sections {
            reduced.discard_section(section);
            if reduced.sections[section].characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0 {
                reduced.selected_comdats[section] = Some(false);
            }
        }
        let all = reduced.symbols.change();
        for index in symbols {
            let symbol = &mut all[index];
            symbol.storage_class = IMAGE_SYM_CLASS_STATIC;
            if symbol.section_number == 0 {
                symbol.section_number = NOWHERE;
            }
        }
        *object = reduced;
    }
    Ok(Vec::new())
}

impl Walk<'_, '_> {
    /// Whether the patch leaves `section` out because nothing reaches it. A
    /// copy another object provides is for the COMDAT selection to drop.
    fn unreached(&self, at: usize, section: usize) -> bool {
        let (object, facts) = (&self.objects[at].1, &self.facts[at]);
        if facts.live[section] || object.is_droppable_section(section) || object.is_kept_dwarf(section) {
            return false;
        }
        match association_owner(&facts.roles, section).and_then(|leader| facts.roles[leader]) {
            Some(Comdat::Leader { key, .. }) => !held_outside(self.state, name_key(key.name(object))),
            Some(Comdat::Unique) | None => true,
            Some(_) => false,
        }
    }

    fn defined_live(&self, key: u128) -> Option<bool> {
        let definers = self.definers.get(&key)?;
        Some(definers.iter().any(|&(at, section)| self.facts[at].live[section]))
    }

    fn reductions(&self) -> Result<Vec<Reduction>, String> {
        let one = |(at, (_, object)): (usize, &(usize, CoffObject<'_>))| {
            let sections: Vec<usize> = (0..object.sections.len()).filter(|&si| self.unreached(at, si)).collect();
            let mut symbols = Vec::new();
            for (index, symbol) in object.symbols.iter().enumerate() {
                let key = self.facts[at].keys[index];
                if let Some(section) = external_definition(&symbol) {
                    if sections.binary_search(&section).is_ok() {
                        symbols.push(index);
                    }
                } else if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                    // A default that nothing in the image takes.
                    if !self.facts[at].wanted[index] && self.weak.contains_key(&key) {
                        symbols.push(index);
                    }
                } else if undefined(&symbol) && !self.facts[at].wanted[index] {
                    // Only code left out refers to it. One the image has
                    // stays, as a use a full link counts too.
                    match self.defined_live(key) {
                        Some(true) => {}
                        Some(false) => symbols.push(index),
                        None if resolves(self.state, key) => {}
                        None if self.weak.contains_key(&key)
                            || self.collected(key).is_some()
                            || importable(self.state, key) =>
                        {
                            symbols.push(index)
                        }
                        None => {
                            let name = String::from_utf8_lossy(object.symbol_name(&symbol)).into_owned();
                            return Err(format!("{}: unused code refers to `{name}`, not known here", object.name));
                        }
                    }
                }
            }
            Ok((sections, symbols))
        };
        self.objects.iter().enumerate().map(one).collect()
    }

    fn collected(&self, key: u128) -> Option<Row> {
        self.state.collected.as_ref()?.get(key)
    }

    /// Whether what the patched objects define of a name is in the image.
    fn live(&self, key: u128) -> bool {
        match self.defined_live(key) {
            Some(live) => live,
            None => {
                self.weak.get(&key).is_some_and(|weak| weak.iter().any(|&(at, index)| self.facts[at].wanted[index]))
            }
        }
    }

    /// The table's changes: what the patched objects define and the image
    /// does not hold.
    fn rows(&self) -> Result<Vec<(u128, Option<Row>)>, String> {
        let Some(table) = &self.state.collected else { return Ok(Vec::new()) };
        let in_patch = |owner: u32| self.state.in_patch.contains(&(owner as usize));
        let mut rows = Vec::new();
        for (key, _) in table.owned(in_patch) {
            if !self.definers.contains_key(&key) && !self.weak.contains_key(&key) {
                if table.used(key, in_patch, |object| self.state.superseded(object)) {
                    return Err("a changed object no longer defines a name that unused code refers to".into());
                }
                rows.push((key, None));
            }
        }
        let any = |at: usize, section: usize| {
            matches!(self.facts[at].roles[section],
                Some(Comdat::Leader { selection, .. }) if selection.is_any())
        };
        let strong = self.definers.iter().map(|definers| (definers, false));
        for ((&key, definers), weak) in strong.chain(self.weak.iter().map(|definers| (definers, true))) {
            let old = table.row(key);
            let shared = !weak && definers.iter().all(|&(at, section)| any(at, section));
            // Another object's definition that the image lacks as well.
            let other = old.filter(|old| !in_patch(old.owner));
            if held_outside(self.state, key) || weak && other.is_some_and(|other| !other.weak) {
                continue;
            }
            if other.is_some_and(|other| !other.weak && !(other.shared && shared)) {
                return Err("a changed object defines a name that unused code of another defines".into());
            }
            let live = self.live(key);
            if live && old.is_none() {
                continue;
            }
            let first = definers.iter().map(|&(at, _)| self.objects[at].0).min().and_then(|at| u32::try_from(at).ok());
            let first = first.ok_or("too many objects")?;
            let owner = other.filter(|other| !live && other.weak == weak).map_or(first, |other| other.owner.min(first));
            rows.push((key, Some(Row { owner, shared, weak, live })));
        }
        Ok(rows)
    }
}
