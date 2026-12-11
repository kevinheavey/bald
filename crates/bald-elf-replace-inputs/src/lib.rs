//! Unchanged objects' references and definitions for names affected by a relink.
pub mod live;
mod selection;
mod users;
use bald_elf_archive_units::AllRecordedKeys;
use bald_elf_replace_elf::{SYMBOL_SIZE, Symbol, string};
use bald_elf_replace_index::{Global, Lookup, Symbols, name_hash};
use bald_elf_replace_others::{Mapped, Others};
use bald_elf_replace_state::State;
use bald_elf_types::{SHN_UNDEF, SHT_SYMTAB, STB_LOCAL};
use bald_fast_relink_plan::ForeignChanges;
use bald_input_cache_format::Loaded;
use bald_input_load::InputContext;
use bald_par::Par;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;
/// An object the relink is not changing that defines a name asked about.
pub struct Held<'a> {
    /// The cache's key for it, or `archive(member)` for a member the link did not select.
    pub key: String,
    pub selected: bool,
    pub data: &'a [u8],
}
/// What the unchanged objects say about some names.
#[derive(Default)]
pub struct Seen {
    /// The names the objects the link has use.
    pub used: FxHashSet<Vec<u8>>,
    /// The held object each name's definition is in: one the link has if any does.
    pub defined: FxHashMap<Vec<u8>, usize>,
    /// An input that could not be read, so `used` may miss a use.
    pub incomplete: Option<String>,
    pub competing: FxHashSet<Vec<u8>>,
}
/// The relink's unchanged objects, mapped on first use.
pub struct Shelf<'l, 'c, 'link> {
    pub loaded: &'l Loaded<'l>,
    changes: &'c ForeignChanges,
    pub state: Option<&'l State>,
    pub keys: &'l bald_input_name::NameHashKeys,
    pub context: &'c InputContext<'link>,
    /// Where the command line has each input it names (what it does not, after).
    pub order: &'c FxHashMap<String, usize>,
    maps: OnceCell<Vec<Mapped<'link>>>,
    /// The inputs the cache keeps no names of.
    pub others: Others<'l, 'c, 'link>,
    /// The objects the patch reads in another form than their files', kept as long.
    pub copies: bald_elf_replace_object::Copies,
    /// The cache's member keys by archive, built once for every reader
    /// (Bald's own debug build's 75,000 took 9 ms each time).
    /// Built in parallel, so a race cell: overlapping first readers each
    /// build it and keep the first.
    pub recorded: bald_par::RaceOnce<AllRecordedKeys<'l, 'l>>,
}
/// Every object's symbol tables, read once for a patch, and an unreadable input.
pub struct Tables<'a> {
    tables: Vec<Table<'a>>,
    incomplete: Option<String>,
    lookup: OnceCell<Lookup>,
}
impl Tables<'_> {
    fn lookup(&self) -> &Lookup {
        // rayon-in-once: a std::cell::OnceCell, which no other thread can reach.
        // A temporary root inside the cell's initializer, as `Lookup::named`
        // has: the cell is built at most once, by whichever query comes first.
        self.lookup.get_or_init(|| {
            bald_par::temp_root(|par| {
                Lookup::new(par.iter(&self.tables).map(|table| Symbols {
                    symtab: table.symtab,
                    strtab: table.strtab,
                    first_global: table.first_global,
                    archive: table.member.name.is_some(),
                }))
            })
        })
    }
    /// The globals named by `hash`: each table, and the global.
    fn named(&self, hash: u64) -> impl Iterator<Item = (usize, Global)> + '_ {
        bald_par::temp_root(|par| self.lookup().named(par, hash))
    }
    /// Selected, unchanged objects' references; the full index is reused if made.
    pub fn references(&self, names: &FxHashSet<Vec<u8>>, skip: &FxHashSet<usize>) -> Option<FxHashSet<Vec<u8>>> {
        self.reference_strength::<false>(names, skip)
    }
    /// Restrict the existing lazy reference scan to strong references when requested.
    pub fn reference_strength<const STRONG: bool>(
        &self,
        names: &FxHashSet<Vec<u8>>,
        skip: &FxHashSet<usize>,
    ) -> Option<FxHashSet<Vec<u8>>> {
        if self.incomplete.is_some() {
            return None;
        }
        let mut used = FxHashSet::default();
        if let Some(lookup) = self.lookup.get() {
            if lookup.unreadable.iter().any(|&k| !skip.contains(&(self.tables[k].member.data.as_ptr() as usize))) {
                return None;
            }
            for name in names {
                for (k, global) in self.named(name_hash(name)) {
                    let table = &self.tables[k];
                    if global.defined
                        || table.member.recorded.is_none()
                        || skip.contains(&(table.member.data.as_ptr() as usize))
                    {
                        continue;
                    }
                    let symbol = Symbol::read(table.symtab, global.symbol as usize * SYMBOL_SIZE)?;
                    if (!STRONG || !global.weak) && string(table.strtab, symbol.name) == Some(name.as_slice()) {
                        used.insert(name.clone());
                    }
                }
            }
        } else {
            // A longer name cannot match; the terminator lets the longest query's.
            let limit = names.iter().map(Vec::len).max().unwrap_or(0).saturating_add(1);
            for table in self.tables.iter().filter(|table| {
                table.member.recorded.is_some() && !skip.contains(&(table.member.data.as_ptr() as usize))
            }) {
                let count = table.symtab.len() / SYMBOL_SIZE;
                for i in table.first_global.min(count)..count {
                    let symbol = Symbol::read(table.symtab, i * SYMBOL_SIZE)?;
                    if symbol.binding() == STB_LOCAL
                        || STRONG && symbol.binding() == bald_elf_types::STB_WEAK
                        || symbol.shndx != u32::from(SHN_UNDEF)
                    {
                        continue;
                    }
                    let end = (symbol.name as usize).saturating_add(limit).min(table.strtab.len());
                    if let Some(name) = string(&table.strtab[..end], symbol.name).filter(|n| names.contains(*n)) {
                        used.insert(name.to_vec());
                    }
                }
            }
        }
        Some(used)
    }
}
/// What says whether an input's record is one to read the input for.
type Keep<'a> = dyn Fn(&str, &bald_input_cache_format::EntryView<'_>) -> bool + Sync + 'a;
/// An object, its symbol and string tables, and the index of its first global.
struct Table<'a> {
    member: Member<'a>,
    symtab: &'a [u8],
    strtab: &'a [u8],
    first_global: usize,
}
/// What one object says: names it uses and defines, and whether it is unreadable.
type Found = (Vec<Vec<u8>>, Vec<(Vec<u8>, bool)>, bool);
/// An unchanged object: its input's path, its member name in an archive, its bytes.
struct Member<'a> {
    path: String,
    name: Option<&'a str>,
    data: &'a [u8],
    /// The key the cache or the state records it under, if the link has it.
    recorded: Option<String>,
}
impl<'l, 'c, 'link> Shelf<'l, 'c, 'link> {
    pub fn new(
        loaded: &'l Loaded<'l>,
        changes: &'c ForeignChanges,
        state: Option<&'l State>,
        keys: &'l bald_input_name::NameHashKeys,
        context: &'c InputContext<'link>,
        machine: u16,
        order: &'c FxHashMap<String, usize>,
    ) -> Self {
        let others = Others::new(loaded, changes, context, machine, order);
        let (maps, copies, recorded) = (OnceCell::new(), Default::default(), bald_par::RaceOnce::new());
        Self { loaded, changes, state, keys, context, order, maps, others, copies, recorded }
    }
    /// Whether an input of the cached link may name one of `names`, other
    /// than to define it in a section (bit 20 of a record), by the cache's
    /// hashes: a yes can be a collision. Objects patches placed are unknown.
    pub fn may_use(&self, names: &FxHashSet<Vec<u8>>) -> bool {
        let wanted: FxHashSet<(u32, u64, u64)> = (names.iter())
            .map(|n| (n.len() as u32, bald_input_name::name_bytes_hash(n), bald_input_name::name_confirm(self.keys, n)))
            .collect();
        let entries: Vec<_> = self.loaded.index.values().collect();
        let used = |m: &bald_input_types::GsymMeta| m.flags & 1 << 20 == 0 && wanted.contains(&(m.len, m.h, m.c));
        bald_par::temp_root(|par| par.into_iter(entries).any(|entry| entry.meta.iter().any(used)))
    }
    /// Those of `names` an input or a placed object names, the objects with `keys` aside.
    pub fn named(&self, names: &FxHashSet<Vec<u8>>, keys: &FxHashSet<String>) -> FxHashSet<Vec<u8>> {
        let key = |n: &Vec<u8>| {
            (n.len() as u32, bald_input_name::name_bytes_hash(n), bald_input_name::name_confirm(self.keys, n))
        };
        let wanted: FxHashMap<(u32, u64, u64), &Vec<u8>> = names.iter().map(|name| (key(name), name)).collect();
        let other =
            |key: &[u8]| std::str::from_utf8(key).is_ok_and(|key| !keys.contains(&bald_elf_replace_old::stable(key)));
        let entries: Vec<_> = self.loaded.index.iter().collect();
        let mut named: FxHashSet<Vec<u8>> = bald_par::temp_root(|par| {
            (par.into_iter(entries))
                .filter(|(key, _)| other(key))
                .flat_map_iter(|(_, entry)| {
                    entry.meta.iter().filter_map(|m| wanted.get(&(m.len, m.h, m.c)).copied().cloned())
                })
                .collect()
        });
        for object in self.state.iter().flat_map(|state| &state.objects).filter(|object| !keys.contains(&object.key)) {
            // A copy it holds spare, the image's being another object's,
            // names it too: that copy is what a link without the other has.
            let all = object.undefined.iter().chain(object.names.iter().map(|name| &name.name)).chain(&object.spare);
            named.extend(all.filter(|name| names.contains(*name)).cloned());
        }
        named
    }
    /// The unchanged input files the cache records, mapped.
    fn maps(&self, par: &Par) -> &[Mapped<'link>] {
        self.maps.get_or_init(|| self.mapped(par, &|_, _| true))
    }
    /// Those of them whose records `keep` takes.
    fn mapped(&self, par: &Par, keep: &Keep<'_>) -> Vec<Mapped<'link>> {
        self.read(par, self.listed(par, keep))
    }
    /// Their paths, each with whether its record holds no name.
    fn listed(&self, par: &Par, keep: &Keep<'_>) -> Vec<(String, bool)> {
        let mut changed: FxHashSet<&str> = (self.changes.files.iter()).map(|input| input.cache_path.as_str()).collect();
        changed.extend((self.changes.churn.iter()).flat_map(|c| c.removed.iter().map(String::as_str)));
        // The link's inputs are the ones its manifest notes.
        let noted = self.others.noted();
        // A large link's records hold millions of names to ask `keep` of.
        let entries: Vec<_> = self.loaded.index.iter().collect();
        let mut paths: Vec<(String, bool)> = (par.into_iter(entries))
            .filter_map(|(key, entry)| Some((std::str::from_utf8(key).ok().filter(|key| keep(key, entry))?, entry)))
            .filter(|(key, _)| !key.ends_with(')') && !changed.contains(key))
            .filter(|(key, _)| noted.is_none_or(|noted| noted.contains(key)))
            .map(|(key, entry)| (key.to_owned(), entry.meta.is_empty()))
            .collect();
        paths.sort_unstable();
        paths
    }
    fn read(&self, par: &Par, paths: Vec<(String, bool)>) -> Vec<Mapped<'link>> {
        // An input rustc renamed is where it is now.
        let renamed: FxHashMap<&str, &str> = (self.changes.cache.rename.iter())
            .flat_map(|rename| &rename.renamed)
            .map(|(cached, now)| (cached.as_str(), now.as_str()))
            .collect();
        par.into_iter(paths)
            .filter_map(|(path, nameless)| {
                let now = renamed.get(path.as_str()).copied().unwrap_or(&path);
                // A thin archive's members are inputs of their own (thousands, in a large link).
                if nameless && bald_elf_replace_others::thin(std::path::Path::new(now)) {
                    return None;
                }
                let map = bald_input_load::shared::read_raw(self.context, std::path::Path::new(now)).ok();
                Some((path, map))
            })
            .collect()
    }
    /// Every unchanged object of `maps` the link has or could select; any unreadable input.
    fn objects(&self, par: &Par, maps: &[Mapped<'link>]) -> (Vec<Member<'_>>, Option<String>) {
        let placed: FxHashSet<&str> = (self.state.iter().flat_map(|s| &s.objects)).map(|o| o.key.as_str()).collect();
        let keys = self.recorded.get_or_init(par, |par| AllRecordedKeys::new(par, self.loaded));
        let inputs: Vec<_> = (maps.iter().map(|(path, map)| (path.as_str(), *map)))
            .chain((self.changes.files.iter()).map(|f| (f.cache_path.as_str(), Some(f.data))))
            .enumerate()
            .collect();
        // Pointer-based exclusion cannot tell shared aliases apart: all are checked first.
        let mut occurrences = FxHashSet::default();
        if let Some((_, (path, _))) =
            inputs.iter().find(|(_, (_, data))| data.is_some_and(|data| !occurrences.insert(data.as_ptr() as usize)))
        {
            return (Vec::new(), Some(format!("{path} shares an input mapping")));
        }
        let read: Vec<_> = par
            .into_iter(inputs)
            .map(|(input, (path, data))| {
                let Some(data) = data else {
                    return (Vec::new(), Some(path.to_owned()));
                };
                if !data.starts_with(b"!<arch>\n") {
                    let objects = (input < maps.len()).then(|| Member {
                        path: path.to_owned(),
                        name: None,
                        data,
                        recorded: Some(path.to_owned()),
                    });
                    return (objects.into_iter().collect(), None);
                }
                let Some(members) = bald_elf_archive_patch::regular_members(data) else {
                    return (Vec::new(), Some(path.to_owned()));
                };
                // A rebuilt archive's members are renamed: each is its unit.
                let objects = members
                    .into_iter()
                    .map(|(name, data)| {
                        let key = format!("{path}({name})");
                        let recorded = keys
                            .get(&key)
                            .or_else(|| placed.contains(bald_elf_replace_old::stable(&key).as_str()).then_some(key));
                        Member { path: path.to_owned(), name: Some(name), data, recorded }
                    })
                    .collect();
                (objects, None)
            })
            .collect();
        let mut objects = Vec::new();
        let mut incomplete = None;
        for (members, error) in read {
            objects.extend(members);
            incomplete = error.or(incomplete);
        }
        (objects, incomplete)
    }
    /// `member`'s key: `archive(member)`, or a file's path.
    fn key(&self, member: &Member<'_>) -> String {
        match member.name {
            Some(name) => format!("{}({name})", member.path),
            None => member.path.clone(),
        }
    }
    pub fn tables(&self) -> Tables<'_> {
        bald_par::temp_root(|par| self.tables_of(par, self.maps(par)))
    }
    /// As [`Self::tables`], of the objects that name one of `names` and of
    /// those that hold others (an archive): what they say of `names` is all
    /// that any says, and a large link's other objects are not read.
    fn tables_for(&self, par: &Par, names: &FxHashSet<Vec<u8>>) -> Tables<'_> {
        let key = |n: &Vec<u8>| {
            (n.len() as u32, bald_input_name::name_bytes_hash(n), bald_input_name::name_confirm(self.keys, n))
        };
        let wanted: FxHashSet<(u32, u64, u64)> = names.iter().map(key).collect();
        // The record of an object a patch has placed is of what it was.
        let placed: FxHashSet<&str> = (self.state.iter().flat_map(|s| &s.objects)).map(|o| o.key.as_str()).collect();
        let names = |key: &str, entry: &bald_input_cache_format::EntryView<'_>| {
            entry.meta.is_empty()
                || entry.meta.iter().any(|m| wanted.contains(&(m.len, m.h, m.c)))
                || placed.contains(bald_elf_replace_old::stable(key).as_str())
        };
        self.tables_of(par, &self.mapped(par, &names))
    }
    /// As [`Self::tables_for`], for the objects the link has that name one
    /// of `names` (`Tables::users`): an archive is read for a member it
    /// selected that does, not for one it could.
    pub fn holding(&self, names: &FxHashSet<Vec<u8>>) -> Tables<'_> {
        let wanted: FxHashSet<_> = names.iter().map(|n| bald_input_name::name_key(self.keys, n)).collect();
        let placed: FxHashSet<&str> = (self.state.iter().flat_map(|s| &s.objects)).map(|o| o.key.as_str()).collect();
        let named = |key: &str, entry: &bald_input_cache_format::EntryView<'_>| {
            entry.meta.is_empty()
                || entry.meta.iter().any(|m| wanted.contains(&(m.len, m.h, m.c)))
                || placed.contains(bald_elf_replace_old::stable(key).as_str())
        };
        let mut archives: FxHashMap<&str, bool> = FxHashMap::default();
        for (key, entry) in self.loaded.index.iter() {
            let Some(key) = std::str::from_utf8(key).ok() else { continue };
            if let Some((archive, _)) = key.strip_suffix(')').and_then(|k| k.rsplit_once('(')) {
                *archives.entry(archive).or_default() |= named(key, entry);
            }
        }
        let keep = |key: &str, entry: &bald_input_cache_format::EntryView<'_>| match archives.get(key) {
            Some(&holds) => holds,
            None => named(key, entry),
        };
        bald_par::temp_root(|par| self.tables_of(par, &self.mapped(par, &keep)))
    }
    /// The tables to ask about `names`: all if read, else the namers', in `narrowed`.
    pub fn asked<'t, 's: 't>(
        &'s self,
        tables: &'t OnceCell<Tables<'s>>,
        narrowed: &'t OnceCell<Tables<'s>>,
        names: &FxHashSet<Vec<u8>>,
    ) -> &'t Tables<'s> {
        tables.get().unwrap_or_else(|| narrowed.get_or_init(|| bald_par::temp_root(|par| self.tables_for(par, names))))
    }
    fn tables_of(&self, par: &Par, maps: &[Mapped<'link>]) -> Tables<'_> {
        let (objects, mut incomplete) = self.objects(par, maps);
        let read: Vec<Result<Option<Table<'_>>, Member<'_>>> = (par.into_iter(objects))
            .map(|member| {
                if let Some((symtab, strtab, first_global)) = bald_elf_replace_elf::symbol_tables(member.data) {
                    return Ok(Some(Table { member, symtab, strtab, first_global }));
                }
                // No symbol table names nothing; not ELF is not linked; malformed may use anything.
                match bald_elf_replace_elf::Elf::parse(member.data) {
                    Some(elf) if !elf.sections.iter().any(|s| s.kind == SHT_SYMTAB) => Ok(None),
                    None if !member.data.starts_with(b"\x7fELF") => Ok(None),
                    Some(_) | None => Err(member),
                }
            })
            .collect();
        let mut tables = Vec::with_capacity(read.len());
        for table in read {
            match table {
                Ok(table) => tables.extend(table),
                Err(member) => incomplete = incomplete.or_else(|| Some(self.key(&member))),
            }
        }
        let place = |t: &Table<'_>| self.order.get(&bald_elf_replace_old::stable(&t.member.path)).copied();
        // Keyed once each, on every core: a key normalizes a member's path,
        // and keying every comparison kept one thread 120 ms on Bald's own
        // debug build, whose archives hold tens of thousands of members.
        par.sort_by_cached_key(&mut tables, |table| place(table).unwrap_or(usize::MAX));
        Tables { tables, incomplete, lookup: OnceCell::new() }
    }
    /// What the objects other than `skip` (by address) say of `names`; those that define one.
    pub fn scan<'t>(
        &self,
        tables: &Tables<'t>,
        names: &FxHashSet<Vec<u8>>,
        skip: &FxHashSet<usize>,
    ) -> (Seen, Vec<Held<'t>>) {
        let incomplete = tables.incomplete.clone();
        // Each name's symbols, by the index.
        let mut found: Vec<Found> = vec![(Vec::new(), Vec::new(), false); tables.tables.len()];
        for name in names {
            for (k, global) in tables.named(name_hash(name)) {
                let table = &tables.tables[k];
                if skip.contains(&(table.member.data.as_ptr() as usize)) {
                    continue;
                }
                let Some(symbol) = Symbol::read(table.symtab, global.symbol as usize * SYMBOL_SIZE) else {
                    continue;
                };
                if string(table.strtab, symbol.name) != Some(name.as_slice()) {
                    continue;
                }
                let found = &mut found[k];
                if global.defined {
                    found.1.push((name.clone(), symbol.binding() != bald_elf_types::STB_WEAK));
                } else {
                    found.0.push(name.clone());
                }
            }
        }
        for &k in &tables.lookup().unreadable {
            found[k].2 = !skip.contains(&(tables.tables[k].member.data.as_ptr() as usize));
        }
        let objects: Vec<&Member<'_>> = tables.tables.iter().map(|t| &t.member).collect();
        let mut seen = Seen { incomplete, ..Seen::default() };
        let mut held = Vec::new();
        let mut strength: FxHashMap<Vec<u8>, bool> = FxHashMap::default();
        for ((used, defined, unreadable), member) in found.into_iter().zip(objects) {
            if unreadable {
                seen.incomplete = Some(format!("{:?}", member.name));
            }
            if used.is_empty() && defined.is_empty() {
                continue;
            }
            // Only the objects the link has use names.
            let key = member.recorded.clone();
            if key.is_some() {
                seen.used.extend(used);
            }
            if defined.is_empty() {
                continue;
            }
            let selected = key.is_some();
            held.push(Held { key: key.unwrap_or_else(|| self.key(member)), selected, data: member.data });
            let index = held.len() - 1;
            for (name, strong) in defined {
                // Selected wins over unselected, strong over an earlier weak: a link's choice.
                if seen.defined.contains_key(&name) {
                    seen.competing.insert(name.clone());
                }
                let was = strength.get(&name).copied();
                let slot = seen.defined.entry(name.clone()).or_insert(index);
                let (had, has) = (held[*slot].selected, selected);
                if was.is_none() || (!had && has) || (had == has && strong && was == Some(false)) {
                    *slot = index;
                    strength.insert(name, strong);
                }
            }
        }
        (seen, held)
    }
}
#[cfg(test)]
mod tests;
impl Shelf<'_, '_, '_> {
    /// Refusal-only archive selection check, shared with the early demand probe.
    pub fn check_archive_demand<'s, const PROVIDER_ONLY: bool>(
        &'s self,
        risky: &FxHashSet<u64>,
        changed: &[bald_elf_replace::Changed<'_>],
        tables: &std::cell::OnceCell<Tables<'s>>,
    ) -> Result<(), String> {
        bald_par::temp_root(|par| {
            // Only a selected member defining one can go: the records say so, no input read.
            let defines = |m: &bald_input_types::GsymMeta| m.flags & (1 << 20 | 256) != 0 && risky.contains(&m.c);
            let member = |(key, entry): &(&&[u8], &bald_input_cache_format::EntryView<'_>)| {
                key.ends_with(b")") && entry.meta.iter().any(defines)
            };
            let confirmed = |name: &Vec<u8>| risky.contains(&bald_input_name::name_confirm(self.keys, name));
            let named = |object: &&bald_elf_replace_state::Object| {
                object.key.ends_with(')')
                    && object.names.iter().map(|name| &name.name).chain(&object.spare).any(confirmed)
            };
            let placed = self.state.is_some_and(|state| state.objects.iter().any(|object| named(&object)));
            if risky.is_empty() || !placed && !par.iter(&self.loaded.index.iter().collect::<Vec<_>>()).any(member) {
                return Ok(());
            }
            let tables = tables.get_or_init(|| self.tables());
            if let Some(input) = &tables.incomplete {
                return Err(format!("an archive selection input is unreadable: {input}"));
            }
            // A member whose demand goes stays if a full link still selects it; so must one
            // that defined such a name and defines it no longer: the name selected it.
            let stable = bald_elf_replace_old::stable;
            let recorded = self.loaded.index.iter().filter(member);
            let mut defined: FxHashSet<String> =
                recorded.filter_map(|(key, _)| std::str::from_utf8(key).ok().map(stable)).collect();
            defined.extend(
                self.state.iter().flat_map(|state| &state.objects).filter(named).map(|object| object.key.clone()),
            );
            // The first each member defines, on every core: a Rust link's define millions.
            let risked = |table: &Table<'s>| -> Result<Option<&'s [u8]>, String> {
                let Some(key) = table.member.recorded.as_deref().filter(|_| table.member.name.is_some()) else {
                    return Ok(None);
                };
                let meta = self.loaded.index.get(key).map(|entry| entry.meta);
                let confirm = |name: &[u8]| bald_input_name::name_confirm(self.keys, name);
                bald_elf_replace_elf::first_risked(
                    (table.symtab, table.strtab, table.first_global),
                    meta,
                    confirm,
                    |hash| risky.contains(&hash),
                )
            };
            let risked: Vec<_> = par.iter(&tables.tables).map(risked).collect();
            let mut selected = None;
            // GNU ld takes a name from the first archive after what asks for it,
            // not from the first there is. A member stays this archive's while
            // an object ahead of the archive asks strongly for a name of it that
            // no object ahead defines and no copy in this or an earlier archive
            // has: GNU ld meets that name undefined here and takes this member.
            // Otherwise who asks first is a full link's to find out.
            let disputed = |k: usize| {
                let (globals, at) = (&tables.lookup().globals, |key: &str| self.order.get(&stable(key)).copied());
                let Some(place) = at(&tables.tables[k].member.path) else { return true };
                let ahead = |key: &str| at(key).is_some_and(|key| key < place);
                let mine: FxHashSet<u64> =
                    globals[k].iter().filter(|global| global.defined).map(|global| global.hash).collect();
                let changed_keys: FxHashSet<String> = changed.iter().map(|c| stable(&c.key)).collect();
                let (mut asked, mut met) = (FxHashSet::default(), FxHashSet::default());
                let loose = tables.tables.iter().zip(globals).filter(|(t, _)| {
                    t.member.name.is_none() && ahead(&t.member.path) && !changed_keys.contains(&stable(&t.member.path))
                });
                for global in loose.flat_map(|(_, globals)| globals).filter(|global| mine.contains(&global.hash)) {
                    let _ = if global.defined {
                        met.insert(global.hash)
                    } else {
                        !global.weak && asked.insert(global.hash)
                    };
                }
                for c in changed.iter().filter(|c| !c.key.ends_with(')') && ahead(&c.key)) {
                    let named = c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.binding() != STB_LOCAL);
                    for (hash, symbol) in named.map(|(i, s)| (name_hash(c.object.symbol_name(i)), s)) {
                        if mine.contains(&hash) && symbol.shndx != u32::from(SHN_UNDEF) {
                            met.insert(hash);
                        } else if mine.contains(&hash) && symbol.binding() == bald_elf_types::STB_GLOBAL {
                            asked.insert(hash);
                        }
                    }
                }
                let later = |&(j, other): &(usize, bald_elf_replace_index::Global)| {
                    j == k
                        || !other.defined
                        || tables.tables[j].member.name.is_none()
                        || at(&tables.tables[j].member.path).is_some_and(|there| place < there)
                };
                !asked.iter().any(|&hash| !met.contains(&hash) && tables.named(hash).all(|copy| later(&copy)))
            };
            for (k, (table, risked)) in tables.tables.iter().zip(risked).enumerate() {
                let goes = table.member.recorded.as_deref().is_some_and(|key| defined.contains(&stable(key)));
                let name = risked?;
                if table.member.name.is_none() || table.member.recorded.is_none() || !goes && name.is_none() {
                    continue;
                }
                if selected.is_none() {
                    selected = Some(selection::selected::<PROVIDER_ONLY>(tables, changed)?);
                }
                if selected.as_ref().is_some_and(|s| !s.contains(&k)) || !self.context.lld() && disputed(k) {
                    let name = name.map_or("a name that goes".into(), String::from_utf8_lossy);
                    return Err(format!("{name} no longer demands its selected archive member"));
                }
            }
            Ok(())
        })
    }
}
