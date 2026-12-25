//! Unchanged objects' references and definitions for names affected by a relink.
pub mod ahead;
pub mod live;
pub mod within;
use bald_elf_archive_units::AllRecordedKeys;
use bald_elf_replace_elf::{SYMBOL_SIZE, Symbol, string};
use bald_elf_replace_filter::Wanted;
use bald_elf_replace_index::name_hash;
use bald_elf_replace_inputs_tables::{Member, Table, Tables};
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
    /// The bytes of the archive that holds it.
    pub archive: Option<&'a [u8]>,
}
impl Held<'_> {
    /// Which of `names`, that this archive member defines, its archive's
    /// index does not give to it, as a stale index may not (`ar rS`): GNU ld
    /// selects by the index, whatever the members define.
    pub fn unindexed<'n>(&self, mut names: FxHashSet<&'n [u8]>) -> Option<&'n [u8]> {
        let archive = self.archive?;
        let body = (self.data.as_ptr() as usize).wrapping_sub(archive.as_ptr() as usize);
        for (name, header) in bald_ar::gnu_symbols(archive).into_iter().flatten() {
            if header.checked_add(60) == Some(body) {
                names.remove(name);
            }
        }
        names.into_iter().min()
    }
}
/// What the unchanged objects say about some names.
#[derive(Default)]
pub struct Seen {
    /// The names the objects the link has use.
    pub used: FxHashSet<Vec<u8>>,
    /// Those of them some object uses strongly.
    pub demanded: FxHashSet<Vec<u8>>,
    /// The held object each name's definition is in: one the link has if any does.
    pub defined: FxHashMap<Vec<u8>, usize>,
    /// An input that could not be read, so `used` may miss a use.
    pub incomplete: Option<String>,
    pub competing: FxHashSet<Vec<u8>>,
    /// The held objects the link has that define each name.
    pub copies: FxHashMap<Vec<u8>, Vec<usize>>,
}
/// The functions the last plan moves, once its pointers are written over.
#[derive(Default)]
pub struct Moved {
    pub functions: Vec<MovedFunction>,
    pub namers: Vec<Namer>,
}
/// What pointers to a function held, and what they are to hold.
pub struct MovedFunction {
    pub name: Vec<u8>,
    pub was: u64,
    pub now: u64,
}
/// An object of the cache's that names some of [`Moved::functions`].
pub struct Namer {
    pub key: Vec<u8>,
    /// Which, and whether it defines that itself.
    pub functions: Vec<(usize, bool)>,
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
    /// For what names them in debug information.
    pub moved: std::cell::RefCell<Moved>,
}
/// What says whether an input's record is one to read the input for.
type Keep<'a> = dyn Fn(&str, &bald_input_cache_format::EntryView<'_>) -> bool + Sync + 'a;
/// What one object says: names it uses and defines, and whether it is unreadable.
type Found = (Vec<(Vec<u8>, bool)>, Vec<(Vec<u8>, bool)>, bool);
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
        let moved = Default::default();
        Self { loaded, changes, state, keys, context, order, maps, others, copies, recorded, moved }
    }
    /// Whether an input of the cached link may name one of `names`, other
    /// than to define it in a section (bit 20 of a record), by the cache's
    /// hashes: a yes can be a collision. Objects patches placed are unknown.
    pub fn may_use(&self, par: &bald_par::Par, names: &FxHashSet<Vec<u8>>) -> bool {
        let wanted = Wanted::new(names.iter().map(|n| (bald_input_name::name_key(self.keys, n), ())));
        let entries: Vec<_> = self.loaded.index.values().collect();
        let used = |m: &bald_input_types::GsymMeta| m.flags & 1 << 20 == 0 && wanted.get(m).is_some();
        par.into_iter(entries).any(|entry| entry.meta().iter().any(used))
    }
    /// [`Self::may_use`], or whether one may define one of `strong`
    /// strongly (bit 19 marks a weak definition), in the same pass.
    pub fn may_use_or_define(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        strong: &FxHashSet<Vec<u8>>,
    ) -> bool {
        let key = |n: &Vec<u8>| bald_input_name::name_key(self.keys, n);
        let wanted = Wanted::new(names.iter().chain(strong).map(|name| (key(name), strong.contains(name))));
        let entries: Vec<_> = self.loaded.index.values().collect();
        let meets = |m: &bald_input_types::GsymMeta| {
            m.flags & (1 << 19 | 1 << 20) != (1 << 19 | 1 << 20)
                && wanted.get(m).is_some_and(|&strong| m.flags & 1 << 20 == 0 || strong)
        };
        par.into_iter(entries).any(|entry| entry.meta().iter().any(meets))
    }
    /// One of `names` an input or a placed object defines strongly, the
    /// objects with `keys` aside: a link that collects an unused definition
    /// leaves no trace of it in the image. The record of a placed object
    /// does not say how strong such a one is: it counts.
    pub fn defined_strongly<'n>(
        &self,
        par: &bald_par::Par,
        names: &'n FxHashSet<Vec<u8>>,
        keys: &FxHashSet<&str>,
    ) -> Option<&'n Vec<u8>> {
        let placed = self.state.iter().flat_map(|state| &state.objects);
        let mut again = placed.clone().filter(|object| !keys.contains(object.key.as_str()));
        let found = again.find_map(|object| {
            let strong = object.names.iter().filter(|name| !name.weak).map(|name| &name.name);
            strong.chain(&object.spare).find_map(|name| names.get(name))
        });
        if found.is_some() {
            return found;
        }
        let key = |n: &Vec<u8>| bald_input_name::name_key(self.keys, n);
        let wanted = Wanted::new(names.iter().map(|name| (key(name), name)));
        // What a patch placed again is as its state says, and an input the
        // link has no more (a codegen unit rustc merged away) defines nothing.
        let mut placed: FxHashSet<&str> = placed.map(|object| object.key.as_str()).collect();
        let removed: Vec<String> = (self.changes.churn.iter().flat_map(|churn| &churn.removed))
            .map(|key| bald_elf_replace_old::stable(key))
            .collect();
        placed.extend(removed.iter().map(String::as_str));
        let other = |key: &[u8]| {
            std::str::from_utf8(key).is_ok_and(|key| {
                let key = bald_elf_replace_old::stable(key);
                !keys.contains(key.as_str()) && !placed.contains(key.as_str())
            })
        };
        let entries: Vec<_> = self.loaded.index.iter().collect();
        par.into_iter(entries).find_map_any(|(input, entry)| {
            let strong = |m: &&bald_input_types::GsymMeta| m.flags & (1 << 19 | 1 << 20) == 1 << 20;
            let name = entry.meta().iter().filter(strong).find_map(|m| wanted.get(m).copied())?;
            other(input).then_some(name)
        })
    }
    /// One of `names` that an input or a placed object refers to strongly, the
    /// objects with `keys` aside. In a section that the link collects, such
    /// a reference is no error if nothing defines the name, but a weak one
    /// that the link keeps is an error then.
    pub fn demanded_strongly<'n>(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<&'n [u8]>,
        keys: &FxHashSet<&str>,
    ) -> Option<&'n [u8]> {
        use bald_input_types::GsymMeta;
        if names.is_empty() {
            return None;
        }
        let stable = bald_elf_replace_old::stable;
        let placed: FxHashMap<&str, _> =
            self.state.iter().flat_map(|state| &state.objects).map(|object| (object.key.as_str(), object)).collect();
        for object in placed.values().filter(|object| !keys.contains(object.key.as_str())) {
            let strong = object.undefined.iter().filter(|name| !object.weak_undefined.contains(name));
            if let Some(name) = strong.filter_map(|name| names.get(name.as_slice())).next() {
                return Some(name);
            }
        }
        let hashed: FxHashMap<u64, &'n [u8]> =
            names.iter().map(|name| (bald_input_name::name_confirm(self.keys, name), *name)).collect();
        const OTHER: u32 = GsymMeta::GROUPED_DEFINITION
            | GsymMeta::REPLACE_FULL_LINK
            | GsymMeta::PLUGIN_IR_DEFINITION
            | 1 << 19
            | 1 << 20;
        let entries: Vec<_> = self.loaded.index.iter().collect();
        par.into_iter(entries).find_map_any(|(key, entry)| {
            let name = entry.meta().iter().filter(|m| m.flags & OTHER == 0).find_map(|m| hashed.get(&m.c))?;
            let key = stable(std::str::from_utf8(key).ok()?);
            (!keys.contains(key.as_str()) && !placed.contains_key(key.as_str())).then_some(*name)
        })
    }
    /// Whether a changed object, recorded as `key` and now defining
    /// `defined`, gives up a weak data definition of a name some input has
    /// as a COMMON. The weak one lost, but a shared library's definition may
    /// displace the COMMON only without it (LLD's order of resolution).
    pub fn uncovers_common(&self, par: &bald_par::Par, key: &str, defined: &FxHashSet<&[u8]>) -> bool {
        use bald_input_types::GsymMeta;
        let hashed = |n: &[u8]| {
            (n.len() as u32, bald_input_name::name_bytes_hash(n), bald_input_name::name_confirm(self.keys, n))
        };
        let mut gone: FxHashSet<(u32, u64, u64)> =
            if let Some(record) = self.state.and_then(|s| s.objects.iter().find(|o| o.key == key)) {
                let weak = record.names.iter().filter(|name| name.weak && !name.function).map(|name| &name.name);
                let lost = weak.chain(&record.spare).map(Vec::as_slice);
                lost.filter(|name| !defined.contains(name)).map(hashed).collect()
            } else {
                let kinds = 1 << 19 | 1 << 20 | GsymMeta::NON_DATA_DEFINITION;
                bald_elf_replace_old::recorded(par, self.loaded, key)
                    .iter()
                    .flat_map(|entry| entry.meta().iter())
                    .filter(|m| m.flags & kinds == 1 << 19 | 1 << 20)
                    .map(|m| (m.len, m.h, m.c))
                    .collect()
            };
        if !gone.is_empty() {
            defined.iter().for_each(|name| {
                gone.remove(&hashed(name));
            });
        }
        if gone.is_empty() {
            return false;
        }
        let entries: Vec<_> = self.loaded.index.values().collect();
        let common = |m: &GsymMeta| m.flags & GsymMeta::REPLACE_FULL_LINK != 0 && gone.contains(&(m.len, m.h, m.c));
        par.into_iter(entries).any(|entry| entry.meta().iter().any(common))
    }
    /// Those of `names` an input or a placed object names, the objects with `keys` aside.
    pub fn named(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        keys: &FxHashSet<String>,
    ) -> FxHashSet<Vec<u8>> {
        let key = |n: &Vec<u8>| bald_input_name::name_key(self.keys, n);
        let wanted = Wanted::new(names.iter().map(|name| (key(name), name)));
        let other =
            |key: &[u8]| std::str::from_utf8(key).is_ok_and(|key| !keys.contains(&bald_elf_replace_old::stable(key)));
        let entries: Vec<_> = self.loaded.index.iter().collect();
        let mut named: FxHashSet<Vec<u8>> = (par.into_iter(entries))
            .filter(|(key, _)| other(key))
            .flat_map_iter(|(_, entry)| entry.meta().iter().filter_map(|m| wanted.get(m).copied().cloned()))
            .collect();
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
            .map(|(key, entry)| (key.to_owned(), entry.meta().is_empty()))
            .collect();
        // A codegen unit a re-placing patch added has no record of its names
        // but the manifest's note: it is read whole, as a record naming
        // nothing would be, or what it reads of moved data stays unpatched.
        if let Some(noted) = noted {
            let index = &self.loaded.index;
            let added = noted.iter().filter(|path| path.ends_with(".rcgu.o") && !changed.contains(**path));
            paths.extend(
                added.filter(|path| !index.contains_key(path.as_bytes())).map(|path| ((*path).to_owned(), true)),
            );
        }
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
                // A thin archive's members are inputs of their own (thousands,
                // in a large link), but those of an archive it nests are
                // recorded as its own, which nothing here reads.
                if nameless && let Some(nests) = bald_elf_replace_others::thin(std::path::Path::new(now)) {
                    return nests.then_some((path, None));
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
                        archive: None,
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
                    .map(|(name, member)| {
                        let key = format!("{path}({name})");
                        let recorded = keys
                            .get(&key)
                            .or_else(|| placed.contains(bald_elf_replace_old::stable(&key).as_str()).then_some(key));
                        Member { path: path.to_owned(), name: Some(name), data: member, archive: Some(data), recorded }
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
    pub fn tables(&self, par: &bald_par::Par) -> Tables<'_> {
        self.tables_of(par, self.maps(par))
    }
    /// As [`Self::tables`], of the objects that name one of `names` and of
    /// those that hold others (an archive): what they say of `names` is all
    /// that any says, and a large link's other objects are not read.
    fn tables_for(&self, par: &Par, names: &FxHashSet<Vec<u8>>) -> Tables<'_> {
        let key = |n: &Vec<u8>| bald_input_name::name_key(self.keys, n);
        let wanted = Wanted::new(names.iter().map(|name| (key(name), ())));
        // The record of an object a patch has placed is of what it was.
        let placed: FxHashSet<&str> = (self.state.iter().flat_map(|s| &s.objects)).map(|o| o.key.as_str()).collect();
        let names = |key: &str, entry: &bald_input_cache_format::EntryView<'_>| {
            entry.meta().is_empty()
                || entry.meta().iter().any(|m| wanted.get(m).is_some())
                || placed.contains(bald_elf_replace_old::stable(key).as_str())
        };
        self.tables_of(par, &self.mapped(par, &names))
    }
    /// As [`Self::tables_for`], for the objects the link has that name one
    /// of `names` (`Tables::users`): an archive is read for a member it
    /// selected that does, not for one it could.
    pub fn holding(&self, par: &bald_par::Par, names: &FxHashSet<Vec<u8>>) -> Tables<'_> {
        let wanted: FxHashSet<_> = names.iter().map(|n| bald_input_name::name_key(self.keys, n)).collect();
        let placed: FxHashSet<&str> = (self.state.iter().flat_map(|s| &s.objects)).map(|o| o.key.as_str()).collect();
        let named = |key: &str, entry: &bald_input_cache_format::EntryView<'_>| {
            entry.meta().is_empty()
                || entry.meta().iter().any(|m| wanted.contains(&(m.len, m.h, m.c)))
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
        self.tables_of(par, &self.mapped(par, &keep))
    }
    /// The link's objects with one of the stable names `keys`, and no
    /// others read: each one's stable name and bytes.
    pub fn keyed(&self, par: &bald_par::Par, keys: &FxHashSet<String>) -> Vec<(String, &[u8])> {
        let archives: FxHashSet<&str> =
            keys.iter().filter_map(|key| key.strip_suffix(')')?.rsplit_once('(')).map(|(archive, _)| archive).collect();
        let keep = |key: &str, _: &bald_input_cache_format::EntryView<'_>| {
            let key = bald_elf_replace_old::stable(key);
            keys.contains(&key) || archives.contains(key.as_str())
        };
        let (objects, _) = self.objects(par, &self.mapped(par, &keep));
        let keyed = |member: &Member<'_>| Some(bald_elf_replace_old::stable(member.recorded.as_deref()?));
        let objects = objects.into_iter().filter_map(|member| Some((keyed(&member)?, member.data)));
        objects.filter(|(key, _)| keys.contains(key)).collect()
    }
    /// The tables to ask about `names`: all if read, else the namers', in `narrowed`.
    pub fn asked<'t, 's: 't>(
        &'s self,
        par: &bald_par::Par,
        tables: &'t OnceCell<Tables<'s>>,
        narrowed: &'t OnceCell<Tables<'s>>,
        names: &FxHashSet<Vec<u8>>,
    ) -> &'t Tables<'s> {
        tables.get().unwrap_or_else(|| narrowed.get_or_init(|| self.tables_for(par, names)))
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
        Tables::new(tables, incomplete)
    }
    /// What the objects other than `skip` (by address) say of `names`; those that define one.
    pub fn scan<'t>(
        &self,
        par: &bald_par::Par,
        tables: &Tables<'t>,
        names: &FxHashSet<Vec<u8>>,
        skip: &FxHashSet<usize>,
    ) -> (Seen, Vec<Held<'t>>) {
        let incomplete = tables.incomplete().map(str::to_owned);
        // Each name's symbols, by the index.
        let mut found: Vec<Found> = vec![(Vec::new(), Vec::new(), false); tables.tables().len()];
        for name in names {
            for (k, global) in tables.named(par, name_hash(name)) {
                let table = &tables.tables()[k];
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
                    found.0.push((name.clone(), symbol.binding() != bald_elf_types::STB_WEAK));
                }
            }
        }
        for &k in tables.lookup(par).unreadable() {
            found[k].2 = !skip.contains(&(tables.tables()[k].member.data.as_ptr() as usize));
        }
        let objects: Vec<&Member<'_>> = tables.tables().iter().map(|t| &t.member).collect();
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
                seen.demanded.extend(used.iter().filter(|(_, strong)| *strong).map(|(name, _)| name.clone()));
                seen.used.extend(used.into_iter().map(|(name, _)| name));
            }
            if defined.is_empty() {
                continue;
            }
            let selected = key.is_some();
            held.push(Held {
                key: key.unwrap_or_else(|| self.key(member)),
                selected,
                data: member.data,
                archive: member.archive,
            });
            let index = held.len() - 1;
            for (name, strong) in defined {
                // Selected wins over unselected, strong over an earlier weak: a link's choice.
                if seen.defined.contains_key(&name) {
                    seen.competing.insert(name.clone());
                }
                if selected {
                    seen.copies.entry(name.clone()).or_default().push(index);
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
impl Shelf<'_, '_, '_> {
    /// Refusal-only archive selection check, shared with the early demand probe.
    pub fn check_archive_demand<'s, const PROVIDER_ONLY: bool>(
        &'s self,
        par: &bald_par::Par,
        risky: &FxHashSet<u64>,
        changed: &[bald_elf_replace::Changed<'_>],
        tables: &std::cell::OnceCell<Tables<'s>>,
    ) -> Result<(), String> {
        // Only a selected member defining one can go: the records say so, no input read.
        let defines = |m: &bald_input_types::GsymMeta| m.flags & (1 << 20 | 256) != 0 && risky.contains(&m.c);
        let member = |(key, entry): &(&&[u8], &bald_input_cache_format::EntryView<'_>)| {
            key.ends_with(b")") && entry.meta().iter().any(defines)
        };
        let confirmed = |name: &Vec<u8>| risky.contains(&bald_input_name::name_confirm(self.keys, name));
        let named = |object: &&bald_elf_replace_state::Object| {
            object.key.ends_with(')') && object.names.iter().map(|name| &name.name).chain(&object.spare).any(confirmed)
        };
        let placed = self.state.is_some_and(|state| state.objects.iter().any(|object| named(&object)));
        if risky.is_empty() || !placed && !par.iter(&self.loaded.index.iter().collect::<Vec<_>>()).any(member) {
            return Ok(());
        }
        let tables = tables.get_or_init(|| self.tables(par));
        if let Some(input) = tables.incomplete() {
            return Err(format!("an archive selection input is unreadable: {input}"));
        }
        // A member whose demand goes stays if a full link still selects it; so must one
        // that defined such a name and defines it no longer: the name selected it.
        let stable = bald_elf_replace_old::stable;
        let recorded = self.loaded.index.iter().filter(member);
        let mut defined: FxHashSet<String> =
            recorded.filter_map(|(key, _)| std::str::from_utf8(key).ok().map(stable)).collect();
        defined
            .extend(self.state.iter().flat_map(|state| &state.objects).filter(named).map(|object| object.key.clone()));
        // The first each member defines, on every core: a Rust link's define millions.
        let risked = |table: &Table<'s>| -> Result<Option<&'s [u8]>, String> {
            let Some(key) = table.member.recorded.as_deref().filter(|_| table.member.name.is_some()) else {
                return Ok(None);
            };
            let meta = self.loaded.index.get(key).map(|entry| entry.meta());
            let confirm = |name: &[u8]| bald_input_name::name_confirm(self.keys, name);
            bald_elf_replace_elf::first_risked(
                (table.symtab, table.strtab, table.first_global),
                meta,
                confirm,
                |hash| risky.contains(&hash),
            )
        };
        let risked: Vec<_> = par.iter(tables.tables()).map(risked).collect();
        // An archive inside a thin one is no input of its own: its members are in no table.
        let tabled: FxHashSet<&str> = tables.tables().iter().map(|table| table.member.path.as_str()).collect();
        let edited = |path: &str| self.changes.files.iter().any(|file| file.cache_path == path);
        let nested = |key: &&String| {
            let archive = key.strip_suffix(')').and_then(|key| key.rsplit_once('(')).map(|(archive, _)| archive);
            archive.is_some_and(|path| !tabled.contains(path) && !edited(path))
        };
        if let Some(member) = defined.iter().filter(nested).min() {
            return Err(format!("a name that goes may have selected {member}, whose archive is not an input"));
        }
        let mut selected = None;
        // GNU ld takes a name from the first archive after what asks for it,
        // not from the first there is. A member stays this archive's while
        // an object ahead of the archive asks strongly for a name of it that
        // no object ahead defines and no copy in this or an earlier archive
        // has: GNU ld meets that name undefined here and takes this member.
        // Otherwise who asks first is a full link's to find out.
        let disputed = |k: usize| {
            let (globals, at) = (tables.lookup(par).globals(), |key: &str| self.order.get(&stable(key)).copied());
            let Some(place) = at(&tables.tables()[k].member.path) else { return true };
            let ahead = |key: &str| at(key).is_some_and(|key| key < place);
            let mine: FxHashSet<u64> =
                globals[k].iter().filter(|global| global.defined).map(|global| global.hash).collect();
            let changed_keys: FxHashSet<String> = changed.iter().map(|c| stable(&c.key)).collect();
            let (mut asked, mut met) = (FxHashSet::default(), FxHashSet::default());
            let loose = tables.tables().iter().zip(globals).filter(|(t, _)| {
                t.member.name.is_none() && ahead(&t.member.path) && !changed_keys.contains(&stable(&t.member.path))
            });
            for global in loose.flat_map(|(_, globals)| globals).filter(|global| mine.contains(&global.hash)) {
                let _ =
                    if global.defined { met.insert(global.hash) } else { !global.weak && asked.insert(global.hash) };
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
                    || tables.tables()[j].member.name.is_none()
                    || at(&tables.tables()[j].member.path).is_some_and(|there| place < there)
            };
            !asked.iter().any(|&hash| !met.contains(&hash) && tables.named(par, hash).all(|copy| later(&copy)))
        };
        for (k, (table, risked)) in tables.tables().iter().zip(risked).enumerate() {
            let goes = table.member.recorded.as_deref().is_some_and(|key| defined.contains(&stable(key)));
            let name = risked?;
            if table.member.name.is_none() || table.member.recorded.is_none() || !goes && name.is_none() {
                continue;
            }
            if selected.is_none() {
                let archives = tables.tables().iter().filter(|table| table.member.recorded.is_some());
                let archives = archives.filter(|table| table.member.name.is_some()).map(|t| t.member.path.as_str());
                let settled = self.settled_ahead(par, archives)?;
                use bald_elf_replace_inputs_tables::selection;
                selected = Some(selection::selected::<PROVIDER_ONLY>(par, tables, changed, settled)?);
            }
            if selected.as_ref().is_some_and(|s| !s.contains(&k)) || !self.context.lld() && disputed(k) {
                let name = name.map_or("a name that goes".into(), String::from_utf8_lossy);
                return Err(format!("{name} no longer demands its selected archive member"));
            }
        }
        Ok(())
    }
}
