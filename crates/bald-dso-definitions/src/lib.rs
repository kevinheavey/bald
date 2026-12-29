//! A shared library's definitions by name: an eager map built only when a
//! pass walks or edits it. Until then a name is
//! answered from the library's `.gnu.hash` (see `bald_dso_gnu_hash`), and only
//! the records looked up are filled in.
//!
//! Records live in one array per library, at the address the eager map holds,
//! so a record reached by lookup is the record a later walk yields and
//! `SharedObject::definition_index` stays pointer arithmetic.
//!
//! An *exact* library (its table covers every definition and no two claim one
//! key; see `Lookup::distinct`) is walked in symbol order from a key list, never
//! through the map, even once an edit has built one: every walk of it sees one
//! order, so passes that pair positions across walks stay aligned. Other
//! libraries walk the map.
mod cell;
mod records;
use bald_dso_gnu_hash::Lookup;
use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::{
    STB_WEAK, STT_COMMON, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_OBJECT, VER_NDX_GLOBAL, VERSYM_HIDDEN,
};
use bald_fill_regions::{Filled, Region};
use bald_input_storage::LinkStorage;
use bald_par::{Once, Par};
use cell::MapCell;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use records::Records;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// DSO parsing indexes a versioned definition twice: once by its base name
/// (when it is the default version) and once by a synthetic `base@version`
/// lookup key for explicit requests. The latter is not an ELF symbol alias
/// and must never become an extra copy-relocation export.
#[inline]
pub fn is_version_lookup_key(name: &[u8], version: Option<&[u8]>) -> bool {
    version.and_then(|v| name.strip_suffix(v)).is_some_and(|base| base.ends_with(b"@"))
}

#[derive(Clone, Copy)]
pub struct DsoSym<'link> {
    pub other: u8,
    pub weak: bool,
    /// STV_PROTECTED: the library binds it locally, so a copy in an executable would split it in two.
    pub protected: bool,
    pub readonly: bool,
    pub sym_type: u8,
    pub first_version: bool,
    /// The defining section's index, for the alignment a copy keeps. Fits in the padding.
    shndx: u16,
    pub size: u64,
    /// Address within the DSO — used to find aliases for COPY relocations.
    pub value: u64,
    /// Exact runtime version name, or None for an unversioned symbol.
    pub version: Option<&'link [u8]>,
}
const _: [(); std::mem::size_of::<(u64, u64, u64, Option<&[u8]>)>()] = [(); std::mem::size_of::<DsoSym<'_>>()];

impl<'link> DsoSym<'link> {
    /// The record of definition `sym`, whose versym index is `vndx`.
    #[inline(always)]
    fn new(sym: &Sym, vndx: u16, readonly: bool, version: Option<&'link [u8]>) -> Self {
        DsoSym {
            other: sym.st_other,
            weak: sym.binding() == STB_WEAK,
            protected: sym.st_other & 3 == 3,
            readonly,
            // A library's STT_COMMON definition is data, as STT_OBJECT is
            // (gABI): reading it as a function would route it through a PLT.
            sym_type: if sym.sym_type() == STT_COMMON { STT_OBJECT } else { sym.sym_type() },
            first_version: vndx <= 2,
            shndx: sym.st_shndx,
            size: sym.st_size,
            value: sym.st_value,
            version,
        }
    }
    #[inline]
    pub fn variant_cc(self) -> bool {
        self.other & 0x80 != 0
    }
    /// Whether GNU ld takes a program's own definition of type `own` for this one, which has its name.
    pub fn stands_for(self, own: u8) -> bool {
        let function = |kind| matches!(kind, STT_FUNC | STT_GNU_IFUNC);
        self.sym_type == own
            || self.sym_type == STT_NOTYPE
            || own == STT_NOTYPE
            || function(self.sym_type) && function(own)
    }
    /// An absolute exported version-node marker has no allocated DSO section.
    pub fn is_absolute(self) -> bool {
        self.shndx == bald_elf_types::SHN_ABS
    }
    pub fn is_common(self) -> bool {
        self.shndx == bald_elf_types::SHN_COMMON
    }
    /// COPY aliases must designate the same storage, not merely equal values.
    pub fn same_location(self, other: Self) -> bool {
        self.shndx == other.shndx && self.value == other.value
    }
    #[inline]
    pub fn location(self) -> (u16, u64) {
        (self.shndx, self.value)
    }
    /// Consumers import IFUNCs as FUNC; the loader reads provider semantics.
    #[inline]
    pub fn import_type(self) -> u8 {
        if self.sym_type == STT_GNU_IFUNC { STT_FUNC } else { self.sym_type }
    }
}

/// The hash [`Definitions::contains_key_hashed`] takes (GNU's, as `.gnu.hash`).
pub fn name_hash(name: &[u8]) -> u32 {
    bald_elf_hash::gnu_hash(name)
}

pub type Map<'link> = FxHashMap<&'link [u8], &'link DsoSym<'link>>;

/// Whether `sym` is read-only in its library: in a read-only section or RELRO.
#[inline(always)]
fn readonly(sections: &[Shdr], relro: &[(u64, u64)], sym: &Sym) -> bool {
    sections.get(sym.st_shndx as usize).is_some_and(|s| s.sh_flags & bald_elf_types::SHF_WRITE == 0)
        || relro.iter().any(|&(start, size)| sym.st_value >= start && sym.st_value - start < size)
}

/// An exact library's keys in symbol order: each visible definition's name
/// (non-hidden ones), then its `name@version`, with the symbol that owns it.
struct KeyList<'link> {
    keys: Vec<&'link [u8]>,
    symbols: Vec<u32>,
    /// How many keys have no version.
    plain: usize,
}

/// A finished run's base keys and symbols, and its versioned keys.
type Run<K> = (Vec<K>, Vec<u32>, Vec<(usize, usize, u32)>);

/// The key list, collected as the parse reads each definition.
pub struct KeyListBuilder<'link> {
    keys: Vec<&'link [u8]>,
    symbols: Vec<u32>,
    /// Each versioned key's start and length in `bytes`, and its symbol.
    versioned: Vec<(usize, usize, u32)>,
    bytes: Vec<u8>,
    /// Later runs, in symbol order, joined only when the list is finished.
    later: Vec<KeyListBuilder<'link>>,
    /// Each definition supplied both a base and a versioned key.
    pairs: bool,
}

impl<'link> KeyListBuilder<'link> {
    pub fn with_capacity(symbols: usize) -> Self {
        Self::for_run(symbols, symbols, 0, true)
    }

    /// One run of a table with `total` symbols after the null symbol.
    /// Only a whole table needs room to append the versioned keys in place.
    pub fn for_run(symbols: usize, total: usize, strtab: usize, versioned: bool) -> Self {
        let versions = if versioned { symbols } else { 0 };
        let entries = if symbols == total { symbols + versions } else { symbols };
        // The string table approximates name length. Leave 16 bytes for
        // the version and round to the same steps as Vec growth.
        let mean = strtab / total.max(1);
        let width = match mean {
            0..48 => 64,
            48..112 => 128,
            _ => 256,
        };
        KeyListBuilder {
            keys: Vec::with_capacity(entries),
            symbols: Vec::with_capacity(entries),
            versioned: Vec::with_capacity(versions),
            // Bound the initial reservation on serial scans of very large libraries.
            bytes: Vec::with_capacity(versions.min(1 << 20) * width),
            later: Vec::new(),
            pairs: true,
        }
    }

    /// Definition `index`, named `name`, in symbol order: its base key unless
    /// `hidden`, and its `name@version` key if it has a version.
    #[inline]
    pub fn push(&mut self, name: &'link [u8], index: usize, hidden: bool, version: Option<&[u8]>) {
        self.pairs &= !hidden && version.is_some();
        if !hidden {
            self.keys.push(name);
            self.symbols.push(index as u32);
        }
        if let Some(version) = version {
            self.versioned.push((self.bytes.len(), name.len() + 1 + version.len(), index as u32));
            self.bytes.extend_from_slice(name);
            self.bytes.push(b'@');
            self.bytes.extend_from_slice(version);
        }
    }

    /// Queue a later run for `finish` to copy in symbol order in parallel.
    pub fn append(&mut self, mut later: Self) {
        let rest = std::mem::take(&mut later.later);
        self.later.push(later);
        self.later.extend(rest);
    }

    /// A large, fully paired run already owns its base names in scan
    /// order. Reuse those prefixes for later walks over the definitions.
    fn place(mut self, storage: &'link LinkStorage) -> (Run<&'link [u8]>, &'link [u8]) {
        let data: &'link [u8] = storage.retain(self.bytes);
        if self.pairs && self.keys.len() >= 512 {
            let mut i = 0;
            while i < self.keys.len() {
                let at = self.versioned[i].0;
                self.keys[i] = &data[at..at + self.keys[i].len()];
                i += 1;
            }
        }
        ((self.keys, self.symbols, self.versioned), data)
    }

    /// All base keys in symbol order, then all versioned keys in symbol order.
    fn finish(mut self, par: &Par, storage: &'link LinkStorage) -> KeyList<'link> {
        let later = std::mem::take(&mut self.later);
        let runs: Vec<KeyListBuilder<'link>> = std::iter::once(self).chain(later).collect();
        let plain = runs.iter().map(|run| run.keys.len()).sum();
        let mut lists = Vec::with_capacity(runs.len());
        let mut bytes: Vec<&'link [u8]> = Vec::with_capacity(runs.len());
        for run in runs {
            let (list, data) = run.place(storage);
            lists.push(list);
            bytes.push(data);
        }
        let (keys, symbols) = join_runs(par, lists, |run, start, len| &bytes[run][start..start + len]);
        KeyList { keys, symbols, plain }
    }
}

/// The base keys of all runs, and behind these the versioned keys of all runs, with their symbols.
/// `spell` gives the versioned key of a run that has this start and length.
fn join_runs<K: Copy + Send + Sync>(
    par: &Par,
    mut runs: Vec<Run<K>>,
    spell: impl Fn(usize, usize, usize) -> K + Sync,
) -> (Vec<K>, Vec<u32>) {
    // A single run already has the entire prefix and room for the suffix.
    if runs.len() == 1 {
        let (mut keys, mut symbols, versioned) = runs.pop().unwrap();
        assert_eq!(keys.len(), symbols.len());
        for (start, len, owner) in versioned {
            keys.push(spell(0, start, len));
            symbols.push(owner);
        }
        return (keys, symbols);
    }
    let (mut keys, mut symbols) = (Vec::new(), Vec::new());
    // One region for each run's base keys, then one for each run's versioned keys.
    let base = runs.iter().map(|run| (run.0.len(), run.0.len()));
    let versioned = runs.iter().map(|run| (run.2.len(), run.2.len()));
    bald_fill_regions::append_pair(par, (&mut keys, &mut symbols), base.chain(versioned), |index, keys, symbols| {
        (copy_keys(&runs, &spell, index, keys), copy_symbols(&runs, index, symbols))
    });
    (keys, symbols)
}

/// Region `index` of the keys in [`join_runs`].
fn copy_keys<'a, K: Copy>(
    runs: &[Run<K>],
    spell: &impl Fn(usize, usize, usize) -> K,
    index: usize,
    mut keys: Region<'a, K>,
) -> Filled<'a, K> {
    if index < runs.len() {
        keys.extend_from_slice(&runs[index].0);
        return keys.finish();
    }
    let run = index - runs.len();
    keys.extend(runs[run].2.iter().map(|&(start, len, _)| spell(run, start, len)));
    keys.finish()
}

/// The symbols that own the keys of [`copy_keys`].
fn copy_symbols<'a, K>(runs: &[Run<K>], index: usize, mut symbols: Region<'a, u32>) -> Filled<'a, u32> {
    if index < runs.len() {
        symbols.extend_from_slice(&runs[index].1);
        return symbols.finish();
    }
    symbols.extend(runs[index - runs.len()].2.iter().map(|&(_, _, owner)| owner));
    symbols.finish()
}

struct Source<'link> {
    lookup: Lookup<'link>,
    records: Records<'link, DsoSym<'link>>,
    sections: &'link [Shdr],
    relro: &'link [(u64, u64)],
    /// Whether any record would enter the map.
    any: bool,
    /// Whether the library is exact (see the crate docs).
    exact: Once<bool>,
    /// Set once every record a walk can yield has been filled.
    filled: bald_par::RaceOnce<()>,
    list: KeyList<'link>,
}

/// A name gets its first strong definition, or else the first weak one. The first definition with a
/// name and version gets both together (`versioned`).
#[inline(always)]
fn bind<'link>(map: &mut Map<'link>, key: &'link [u8], versioned: bool, entry: &'link DsoSym<'link>) {
    let current = map.entry(key).or_insert(entry);
    if !versioned && current.weak && !entry.weak {
        *current = entry;
    }
}

/// Every key of a library with `count` symbols, and the definition that it names.
fn bind_all<'link>(list: &KeyList<'link>, count: usize, record: impl Fn(usize) -> &'link DsoSym<'link>) -> Map<'link> {
    let mut map = Map::default();
    map.reserve(2 * count);
    for at in 0..list.keys.len() {
        bind(&mut map, list.keys[at], at >= list.plain, record(list.symbols[at] as usize));
    }
    map
}

impl<'link> Source<'link> {
    fn exact(&self) -> bool {
        *self.exact.get_or_init(|| self.lookup.distinct())
    }

    /// Fill every record the key list names before a full walk, in parallel:
    /// a walk then reads them instead of filling each one serially.
    ///
    /// A race cell, which never waits: walks that overlap fill together, and
    /// `record` writes each record once.
    fn fill(&self, par: &Par) {
        if self.filled.get().is_some() {
            return;
        }
        self.filled.get_or_init(par, |par| {
            let symbols = &self.list.symbols;
            if symbols.len() >= 4096 {
                par.chunks(symbols, 1024).for_each(|chunk| {
                    for &index in chunk {
                        self.record(index as usize);
                    }
                });
            }
        });
    }

    #[inline(always)]
    fn record(&self, index: usize) -> &&'link DsoSym<'link> {
        self.records.get(index, || self.make(index))
    }

    #[inline(always)]
    fn make(&self, index: usize) -> DsoSym<'link> {
        let lookup = self.lookup;
        let sym = &lookup.symbols()[index];
        let vndx = lookup.versym(index) & !VERSYM_HIDDEN;
        let version = (vndx > VER_NDX_GLOBAL).then(|| lookup.version_name(vndx)).flatten();
        DsoSym::new(sym, vndx, readonly(self.sections, self.relro, sym), version)
    }

    fn build_map(&self) -> Map<'link> {
        bind_all(&self.list, self.lookup.symbols().len(), |index| *self.record(index))
    }
}

#[derive(Clone)]
pub struct Definitions<'link> {
    map: MapCell<'link>,
    source: Option<Arc<Source<'link>>>,
    /// An edit changed the map: an exact library's walks filter through it.
    edited: bool,
    /// Each key's link-keyed confirmation hash, in [`Definitions::keys`]
    /// order; an edit drops it.
    confirms: bald_par::RaceOnce<Confirms>,
}

/// Confirmation hashes and the link keys (address and first words) they use.
#[derive(Clone)]
struct Confirms {
    keys: (usize, [u64; 2]),
    hashes: Box<[u64]>,
}

fn keys_identity(keys: &bald_input_name::NameHashKeys) -> (usize, [u64; 2]) {
    let words = keys.words();
    (std::ptr::from_ref(keys) as usize, [words[0], words[1]])
}

impl Default for Definitions<'_> {
    fn default() -> Self {
        Self::eager(Map::default())
    }
}

impl<'link> From<Map<'link>> for Definitions<'link> {
    fn from(map: Map<'link>) -> Self {
        Self::eager(map)
    }
}

/// A walk of an exact library's keys, or of the map.
pub struct Iter<'a, 'link>(Walk<'a, 'link>);

enum Walk<'a, 'link> {
    Map(std::collections::hash_map::Iter<'a, &'link [u8], &'link DsoSym<'link>>),
    List {
        source: &'a Source<'link>,
        keys: Listed<'a, 'link>,
        /// After an edit, the map the walk keeps to.
        edited: Option<&'a Map<'link>>,
    },
}

type Listed<'a, 'link> = std::iter::Zip<std::slice::Iter<'a, &'link [u8]>, std::slice::Iter<'a, u32>>;

/// The next listed key that an edited map still has, with its record there.
fn next_kept<'a, 'link>(
    keys: &mut Listed<'a, 'link>,
    map: &'a Map<'link>,
) -> Option<(&'a &'link [u8], &'a &'link DsoSym<'link>)> {
    loop {
        let (key, _) = keys.next()?;
        if let Some(record) = map.get(*key) {
            return Some((key, record));
        }
    }
}

impl<'a, 'link> Iterator for Iter<'a, 'link> {
    type Item = (&'a &'link [u8], &'a &'link DsoSym<'link>);
    fn next(&mut self) -> Option<Self::Item> {
        match self.0 {
            Walk::Map(ref mut iter) => iter.next(),
            Walk::List { source, ref mut keys, edited: None } => {
                let (key, &symbol) = keys.next()?;
                Some((key, source.record(symbol as usize)))
            }
            Walk::List { ref mut keys, edited: Some(map), .. } => next_kept(keys, map),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match &self.0 {
            Walk::Map(iter) => iter.size_hint(),
            Walk::List { keys, edited: None, .. } => keys.size_hint(),
            Walk::List { keys, .. } => (0, keys.size_hint().1),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Version<'a> {
    Missing,
    Unversioned,
    Named(&'a [u8]),
}
impl Version<'_> {
    pub fn matches(self, wanted: &[u8]) -> bool {
        matches!(self,Self::Named(name) if name==wanted)
    }
}
impl<'link> Definitions<'link> {
    pub fn eager(map: Map<'link>) -> Self {
        Definitions { map: MapCell::full(map), source: None, edited: false, confirms: bald_par::RaceOnce::new() }
    }

    /// Fill records on demand. `any` means the eager map would be nonempty.
    pub fn lazy(
        par: &Par,
        storage: &'link LinkStorage,
        lookup: Lookup<'link>,
        sections: &'link [Shdr],
        relro: &'link [(u64, u64)],
        any: bool,
        keys: KeyListBuilder<'link>,
    ) -> Self {
        let list = keys.finish(par, storage);
        let records = Records::new(storage, lookup.symbols().len());
        let exact = Once::new();
        let filled = bald_par::RaceOnce::new();
        let source = Source { lookup, records, sections, relro, any, exact, filled, list };
        let map = MapCell::new();
        Definitions { map, source: Some(Arc::new(source)), edited: false, confirms: bald_par::RaceOnce::new() }
    }

    /// The address of the first record. The others follow in the order of the symbols.
    pub fn records_base(&self) -> usize {
        self.source.as_ref().map_or(0, |source| source.records.base())
    }

    /// Cached `name_confirm` values in [`Self::keys`] order under `keys`.
    /// Another link's keys can occupy the cache, yielding `None`.
    #[track_caller]
    pub fn confirms(&self, par: &Par, keys: &bald_input_name::NameHashKeys) -> Option<&[u64]> {
        // Overlapping lookups keep the first answer for the same keys.
        let cached = match self.confirms.get() {
            Some(cached) => cached,
            None => self.confirms.get_or_init(par, |par| {
                let hash = |name: &&[u8]| bald_input_name::name_confirm(keys, name);
                let hashes = match self.key_slice() {
                    Some(names) if names.len() >= 1024 => par.iter(names).with_min_len(256).map(hash).collect(),
                    Some(names) => names.iter().map(hash).collect(),
                    None => self.keys().map(hash).collect(),
                };
                Confirms { keys: keys_identity(keys), hashes }
            }),
        };
        (cached.keys == keys_identity(keys)).then_some(&cached.hashes[..])
    }

    /// Whether an edit (LTO) has changed these definitions since the parse.
    pub fn is_edited(&self) -> bool {
        self.edited
    }

    /// Whether walks run in symbol order (an exact library; see the crate docs).
    pub fn in_symbol_order(&self) -> bool {
        self.exact().is_some()
    }

    fn exact(&self) -> Option<&Source<'link>> {
        self.source.as_deref().filter(|source| source.exact())
    }

    /// The eager map. Prefer [`Self::iter`] to avoid building it on exact libraries.
    #[track_caller]
    pub fn map(&self) -> &Map<'link> {
        if bald_env::defs_trace() && self.source.is_some() && self.map.get().is_none() {
            eprintln!("bald: definitions built at {}", std::panic::Location::caller());
        }
        self.map.get_or_init(|| self.source.as_deref().map(Source::build_map).unwrap_or_default())
    }

    /// The eager map, for an edit; later lookups read it instead of the table.
    #[track_caller]
    pub fn map_mut(&mut self) -> &mut Map<'link> {
        self.map();
        self.edited = true;
        self.confirms = bald_par::RaceOnce::new();
        self.map.get_mut().expect("built above")
    }

    pub fn get(&self, name: &[u8]) -> Option<&&'link DsoSym<'link>> {
        self.get_with(name, || bald_elf_hash::gnu_hash(name))
    }

    /// [`Definitions::get`], taking `name`'s GNU hash from `hash` if it needs
    /// it: a caller that asks many libraries computes it once.
    #[inline]
    pub fn get_with(&self, name: &[u8], hash: impl FnOnce() -> u32) -> Option<&&'link DsoSym<'link>> {
        if let Some(map) = self.map.get() {
            return map.get(name);
        }
        let source = self.source.as_deref()?;
        if !source.lookup.hashed() {
            return self.map().get(name);
        }
        source.lookup.find_hashed(name, hash()).map(|index| source.record(index))
    }

    /// Resolve without materializing a record when GNU hash lookup is available.
    pub fn version_of(&self, name: &[u8]) -> Version<'link> {
        self.version_of_with(name, || name_hash(name))
    }
    /// Like [`Self::version_of`], sharing [`name_hash`] across providers.
    pub fn version_of_with(&self, name: &[u8], hash: impl FnOnce() -> u32) -> Version<'link> {
        let version = match self.source.as_deref() {
            Some(source) if self.map.get().is_none() && source.lookup.hashed() => {
                let Some(i) = source.lookup.find_hashed(name, hash()) else { return Version::Missing };
                let vndx = source.lookup.versym(i) & !VERSYM_HIDDEN;
                (vndx > VER_NDX_GLOBAL).then(|| source.lookup.version_name(vndx)).flatten()
            }
            _ => {
                let Some(symbol) = self.get(name) else { return Version::Missing };
                symbol.version
            }
        };
        version.map_or(Version::Unversioned, Version::Named)
    }
    /// Symbol index for `name` in the library's `.gnu.hash`, or None without a covering table.
    pub fn hashed(&self, name: &[u8]) -> Option<Option<usize>> {
        let source = self.source.as_deref().filter(|source| source.lookup.hashed())?;
        Some(source.lookup.find(name))
    }

    /// Confirm a spelling in the unversioned part of [`Self::key_slice`].
    /// A miss is inconclusive, including for a stale GNU hash table.
    pub fn lists_base_key(&self, name: &[u8]) -> bool {
        Self::lists_key(name, false)(self)
    }

    /// Confirm the actual key, since a symbol can own both spellings.
    pub fn lists_key(name: &[u8], versioned: bool) -> impl Fn(&Self) -> bool {
        let find = Lookup::query(name);
        move |defs| {
            let Some(source) = defs.exact().filter(|_| !defs.edited) else { return false };
            let Some(index) = find(&source.lookup) else { return false };
            let KeyList { keys, symbols, plain } = &source.list;
            let part = if versioned { *plain..keys.len() } else { 0..*plain };
            symbols[part.clone()].binary_search(&(index as u32)).is_ok_and(|at| keys[part.start + at] == name)
        }
    }

    /// Check for a stale GNU table on failure. Builds the eager map.
    pub fn table_misses(&self, name: &[u8]) -> bool {
        self.source.as_deref().is_some_and(|source| source.lookup.hashed() && source.lookup.find(name).is_none())
            && self.map().contains_key(name)
    }

    /// [`Self::contains_key`] given the full [`name_hash`].
    pub fn contains_key_hashed(&self, name: &[u8], hash: u32) -> bool {
        self.contains_with(name, |lookup| lookup.find_hashed(name, hash))
    }

    /// Prepare one [`Self::contains_key`] test for use across libraries.
    pub fn provides(name: &[u8]) -> impl Fn(&Self) -> bool {
        let probe = Lookup::query(name);
        move |defs| defs.contains_with(name, &probe)
    }

    pub fn contains_key(&self, name: &[u8]) -> bool {
        self.contains_with(name, |lookup| lookup.find(name))
    }

    #[inline]
    fn contains_with(&self, name: &[u8], find: impl FnOnce(&Lookup<'link>) -> Option<usize>) -> bool {
        if let Some(map) = self.map.get() {
            return map.contains_key(name);
        }
        match self.source.as_deref() {
            Some(source) if source.lookup.hashed() => find(&source.lookup).is_some(),
            Some(_) => self.map().contains_key(name),
            None => false,
        }
    }

    pub fn is_empty(&self) -> bool {
        match (self.map.get(), self.source.as_deref()) {
            (Some(map), _) => map.is_empty(),
            (None, Some(source)) => !source.any,
            (None, None) => true,
        }
    }

    #[track_caller]
    pub fn len(&self) -> usize {
        self.key_slice().map_or_else(|| self.map().len(), <[_]>::len)
    }

    #[track_caller]
    pub fn get_key_value(&self, name: &[u8]) -> Option<(&&'link [u8], &&'link DsoSym<'link>)> {
        self.map().get_key_value(name)
    }

    /// Every key and record: in symbol order for an exact library, else in
    /// the map's order.
    #[track_caller]
    pub fn iter(&self, par: &Par) -> Iter<'_, 'link> {
        self.walk(Some(par))
    }

    /// [`Definitions::iter`] without the parallel fill: each record is
    /// filled as the walk reaches it. For a walk inside a blocking section
    /// (a cell initializer, a lock), after an `iter` outside it filled them.
    #[track_caller]
    pub fn iter_serial(&self) -> Iter<'_, 'link> {
        self.walk(None)
    }

    /// [`Definitions::iter`]; with `par`, an exact library's records are
    /// filled in parallel first.
    #[track_caller]
    fn walk(&self, par: Option<&Par>) -> Iter<'_, 'link> {
        match self.exact() {
            Some(source) => {
                if let Some(par) = par {
                    source.fill(par);
                }
                let list = &source.list;
                let edited = self.edited.then(|| self.map());
                Iter(Walk::List { source, keys: list.keys.iter().zip(list.symbols.iter()), edited })
            }
            None => Iter(Walk::Map(self.map().iter())),
        }
    }

    /// The prefix of [`Self::key_slice`] before the generated `name@version` keys.
    pub fn base_key_slice(&self) -> Option<&[&'link [u8]]> {
        let list = &self.exact().filter(|_| !self.edited)?.list;
        Some(&list.keys[..list.plain])
    }

    /// An exact, unedited library's keys, in [`Definitions::iter`]'s order.
    pub fn key_slice(&self) -> Option<&[&'link [u8]]> {
        self.exact().filter(|_| !self.edited).map(|source| &source.list.keys[..])
    }

    /// Every key, in [`Definitions::iter`]'s order, without its record.
    #[track_caller]
    pub fn keys(&self) -> impl Iterator<Item = &&'link [u8]> + '_ {
        let listed = self.exact().filter(|_| !self.edited).map(|source| source.list.keys.iter());
        // Without the fill: an edited library's walk reads the map, not
        // the records, and the map's walk fills nothing.
        let walked = listed.is_none().then(|| self.walk(None).map(|(key, _)| key));
        listed.into_iter().flatten().chain(walked.into_iter().flatten())
    }

    #[track_caller]
    pub fn values<'a>(&'a self, par: &Par) -> impl Iterator<Item = &'a &'link DsoSym<'link>> + use<'a, 'link> {
        self.iter(par).map(|(_, value)| value)
    }

    /// Visit [`Self::key_slice`] over `range` with symbol indices, without records.
    /// Returns false without visiting if the slice is unavailable.
    pub fn for_each_key(&self, range: std::ops::Range<usize>, mut visit: impl FnMut(&'link [u8], usize)) -> bool {
        let Some(source) = self.exact().filter(|_| !self.edited) else { return false };
        let list = &source.list;
        for (key, &symbol) in list.keys[range.clone()].iter().zip(&list.symbols[range]) {
            visit(key, symbol as usize);
        }
        true
    }

    /// Key `at` in [`Self::key_slice`] with the owning symbol's index.
    pub fn key_at(&self, at: usize) -> Option<(&'link [u8], usize)> {
        let list = &self.exact().filter(|_| !self.edited)?.list;
        Some((list.keys.get(at)?, *list.symbols.get(at)? as usize))
    }

    /// Length of [`Self::key_slice`], or zero if unavailable.
    pub fn key_count(&self) -> usize {
        self.exact().filter(|_| !self.edited).map_or(0, |source| source.list.keys.len())
    }

    /// Like [`Self::for_each_key`] over all keys, including raw `.dynsym` entries.
    pub fn for_each_raw_key(&self, mut visit: impl FnMut(&'link [u8], usize, &'link Sym)) -> bool {
        let Some(source) = self.exact().filter(|_| !self.edited) else { return false };
        let list = &source.list;
        let symbols = source.lookup.symbols();
        for (key, &index) in list.keys.iter().zip(&list.symbols) {
            let index = index as usize;
            visit(key, index, &symbols[index]);
        }
        true
    }

    /// The record of symbol `index` of an exact library, as a walk yields it.
    pub fn record(&self, index: usize) -> Option<&&'link DsoSym<'link>> {
        self.exact().map(|source| source.record(index))
    }

    /// Parallel [`Self::iter`], preserving symbol order for exact libraries.
    #[track_caller]
    pub fn par_iter<'a>(
        &'a self,
        par: &Par,
    ) -> impl ParallelIterator<Item = (&'a &'link [u8], &'a &'link DsoSym<'link>)> + use<'a, 'link> {
        match self.exact().filter(|_| !self.edited) {
            Some(source) => {
                source.fill(par);
                let list = &source.list;
                rayon::iter::Either::Left(
                    par.iter(&list.keys)
                        .zip(par.iter(&list.symbols))
                        .map(|(key, &symbol)| (key, source.record(symbol as usize))),
                )
            }
            None => {
                let all = self.iter(par).collect::<Vec<_>>();
                rayon::iter::Either::Right(par.into_iter(all))
            }
        }
    }
}

impl<'link> std::ops::Index<&[u8]> for Definitions<'link> {
    type Output = &'link DsoSym<'link>;
    fn index(&self, name: &[u8]) -> &Self::Output {
        self.get(name).expect("a defined name")
    }
}

/// What the proofs assume of [`join_runs`].
#[test]
fn joined_runs_follow_each_other() {
    let run = |keys: &[usize], versioned: &[(usize, usize, u32)]| -> Run<usize> {
        (keys.to_vec(), keys.iter().map(|&key| key as u32 + 100).collect(), versioned.to_vec())
    };
    let spell = |run: usize, start: usize, len: usize| 1000 * (run + 1) + 10 * start + len;
    let some = [run(&[1, 2, 3], &[(4, 5, 6)]), run(&[], &[]), run(&[], &[(7, 8, 9), (1, 2, 3)]), run(&[9], &[])];
    bald_test_support_par::par(|par| {
        for runs in [&some[..0], &some[1..2], &some[..1], &some[2..3], &some[3..], &some[2..], &some] {
            let (keys, symbols) = join_runs(par, runs.to_vec(), spell);
            let mut wanted: Vec<usize> = runs.iter().flat_map(|run| run.0.iter().copied()).collect();
            let mut owners: Vec<u32> = runs.iter().flat_map(|run| run.1.iter().copied()).collect();
            for (index, run) in runs.iter().enumerate() {
                wanted.extend(run.2.iter().map(|&(start, len, _)| spell(index, start, len)));
                owners.extend(run.2.iter().map(|&(.., owner)| owner));
            }
            assert_eq!((keys, symbols), (wanted, owners));
        }
        for symbols in [vec![], vec![1, 2]] {
            let uneven = [(vec![1], symbols, vec![])];
            let joined = std::panic::AssertUnwindSafe(|| join_runs(par, uneven.into(), spell));
            assert!(std::panic::catch_unwind(joined).is_err(), "a run needs a symbol for each key");
        }
    });
}
