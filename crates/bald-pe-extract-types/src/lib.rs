#![cfg_attr(doctest, doc = include_str!("../tests/cache.md"))]

use bald_archive_extract as archive_extract;
use bald_coff as coff;
use bald_coff_archive as coff_archive;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_UNDEFINED};
use bald_pe_symbol_plan::SymbolPlan;
use rayon::prelude::*;
use std::mem::take;
use std::sync::Arc;

pub mod aliases;
pub mod loaded;
use bald_pe_archive_names::{ArchiveNames, HashedNames};

pub type ParsedCoff<'a> = Arc<coff::CoffObject<'a>>;

/// Definition positions in object order. Generated objects define their
/// symbols at the start of the command line, but keep their reference slots.
pub struct DefinitionSlots(Vec<usize>);

impl DefinitionSlots {
    /// Returns the first invalid input slot before asking whether it is generated.
    #[inline]
    pub fn derive(slots: &[usize], inputs: usize, generated: impl Fn(usize) -> bool) -> Result<Self, usize> {
        let mut definitions = Vec::with_capacity(slots.len());
        for &slot in slots {
            if slot >= inputs {
                return Err(slot);
            }
            definitions.push(if generated(slot) { 0 } else { slot });
        }
        Ok(Self(definitions))
    }

    #[inline]
    pub fn as_slice(&self) -> &[usize] {
        &self.0
    }
}

type Member = (usize, u64);

/// Mixed cache key. MAX denotes a direct input. Offset zero is a real /START-LIB member.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ObjectKey(Member);

#[inline]
pub const fn direct_object_key(slot: usize) -> ObjectKey {
    ObjectKey((slot, u64::MAX))
}

/// A checked archive location, reusable across object and symbol lookups.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MemberKey(Member);
impl MemberKey {
    #[inline]
    pub const fn start_lib(slot: usize) -> Self {
        Self((slot, 0))
    }
    #[inline]
    pub fn new(loc: Member) -> Option<Self> {
        (loc.1 != u64::MAX).then_some(Self(loc))
    }
    #[inline]
    pub fn location(self) -> Member {
        self.0
    }
    #[inline]
    pub fn object_key(self) -> ObjectKey {
        ObjectKey(self.0)
    }
}
impl ObjectKey {
    #[inline]
    pub fn member(self) -> Option<MemberKey> {
        MemberKey::new(self.0)
    }
}

type Repeats = rustc_hash::FxHashMap<usize, Vec<usize>>;

/// Count rows while filtering a live archive scan, in slot order.
pub struct ProviderRows {
    entries: Vec<(usize, Member)>,
    starts: Vec<usize>,
    again: Vec<Again>,
}
impl ProviderRows {
    pub fn new(size: usize) -> Self {
        Self { entries: Vec::new(), starts: vec![0; size + 1], again: Vec::new() }
    }
    /// Note that `member`'s archive has listed `id` before.
    pub fn push_again(&mut self, id: usize, member: Member) {
        self.again.push((member.0, id, member.1));
    }
    #[inline]
    pub fn push(&mut self, id: usize, member: Member) {
        self.starts[id + 1] += 1;
        self.entries.push((id, member));
    }
    pub fn finish(self, repeats: Repeats) -> ProviderCandidates {
        ProviderCandidates::scatter(&self.entries, self.starts, &self.again, repeats)
    }
}

/// A member that an archive lists for a name after another: the archive, the name, and the member's offset.
pub type Again = (usize, usize, u64);

/// Each name ID's providers past its first definer, with repeats derived at lookup.
/// The directory and members must remain in the order computed together.
#[derive(Clone, Debug, Default)]
pub struct ProviderCandidates {
    starts: Vec<usize>,
    members: Vec<Member>,
    repeats: Repeats,
    again: Vec<Again>,
    /// Each repeated archive's first occurrence.
    first_of: rustc_hash::FxHashMap<usize, usize>,
}
impl ProviderCandidates {
    /// Borrow the already filtered entries recorded during indexing.
    pub fn from_entries(entries: &[(usize, Member)], size: usize, again: &[Again], repeats: Repeats) -> Self {
        let mut starts = vec![0; size + 1];
        for &(id, _) in entries {
            starts[id + 1] += 1;
        }
        Self::scatter(entries, starts, again, repeats)
    }
    fn scatter(entries: &[(usize, Member)], mut starts: Vec<usize>, again: &[Again], repeats: Repeats) -> Self {
        for id in 1..starts.len() {
            starts[id] += starts[id - 1];
        }
        let (mut members, mut next) = (vec![(0, 0); entries.len()], starts.clone());
        for &(id, member) in entries {
            members[next[id]] = member;
            next[id] += 1;
        }
        let mut again = again.to_vec();
        again.sort_unstable();
        let first_of = repeats.iter().flat_map(|(&first, all)| all.iter().map(move |&repeat| (repeat, first)));
        Self { starts, members, first_of: first_of.collect(), repeats, again }
    }
    /// The offsets of the members that archive `slot` lists for `id` after its first one, ascending.
    pub fn again(&self, slot: usize, id: usize) -> impl Iterator<Item = u64> + '_ {
        let slot = self.first_of.get(&slot).copied().unwrap_or(slot);
        let at = self.again.partition_point(|&(archive, name, _)| (archive, name) < (slot, id));
        let listed = self.again[at..].iter().take_while(move |&&(archive, name, _)| (archive, name) == (slot, id));
        listed.map(|&(.., offset)| offset)
    }
    /// `id`'s providers beyond `first`, its first definer.
    pub fn providers(&self, id: usize, first: Option<Member>) -> impl Iterator<Item = Member> + '_ {
        let stored = self.starts.get(id..id + 2).map_or(&[][..], |at| &self.members[at[0]..at[1]]).iter().copied();
        let repeats = |(slot, at)| self.repeats.get(&slot).into_iter().flatten().map(move |&repeat| (repeat, at));
        stored.clone().chain(first.into_iter().chain(stored).flat_map(repeats))
    }
}

/// What indexing recorded of the providers beyond each name's first definer.
#[derive(Default)]
pub struct ProviderEntries {
    /// Each (ID, provider), one for each archive, in slot order.
    pub entries: Vec<(usize, Member)>,
    /// Each ID's last archive in `entries`.
    pub last: Vec<usize>,
    /// The members that one archive lists for a name after another.
    pub again: Vec<Again>,
    pub repeats: Repeats,
}

#[derive(Clone, Copy)]
pub struct ExportRoots<'a> {
    pub requests: &'a [bald_pe_export_request::ExportRequest],
    pub i386: bool,
    /// The lld-link driver, rather than a GNU-style (MinGW) one.
    pub msvc: bool,
    pub gnu: bool,
    pub auto_import: bool,
    /// lld-link's MinGW mode: `@N` alone decorates no name.
    pub mingw: bool,
    pub fixup: bool,
}

pub const COMPACT_INPUT_ARENA_MIN_FILES: usize = 64;
pub const COMPACT_INPUT_ARENA_BLOCK: usize = 512 * 1024;

/// A structured DEF request's byte-exact native root, excluding forwarders.
pub fn explicit_local_export_target(request: &bald_pe_export_request::ExportRequest) -> Option<&[u8]> {
    request.local_target()
}

pub struct CachedArchive<'a> {
    /// Its members, walked or read as extraction asks for them.
    pub members: coff_archive::Members<'a>,
    /// A `/START-LIB` object: one member, at offset 0, named by its path.
    pub lazy_object: bool,
    /// The symbol index in first-linker-member order, and whether a sorted
    /// second linker member orders lld-link's walk by name instead.
    /// A repeated library shares its first occurrence's.
    pub index: std::sync::Arc<Vec<(&'a [u8], u64)>>,
    /// Each `index` entry's interned name.
    pub index_ids: std::sync::Arc<Vec<usize>>,
    pub sorted_index: coff_archive::Traversal,
}

impl<'a> CachedArchive<'a> {
    pub fn member(&self, offset: u64) -> Option<coff_archive::Member<'a>> {
        self.members.get(offset).map(|(member, _)| member)
    }
    /// A thin archive's member at `offset`: its file, beside `archive`, and the object name a link gives it.
    pub fn thin_member(&self, archive: &std::path::Path, offset: u64) -> Option<(std::path::PathBuf, String)> {
        let coff_archive::Member::Thin(name) = self.member(offset)? else {
            return None;
        };
        let path = archive.parent().unwrap_or_else(|| std::path::Path::new(".")).join(name);
        let object = format!("{}({})", bald_input_file_name::of_path(archive), bald_coff_archive::path_identity(&path));
        Some((path, object))
    }
}

impl CachedArchive<'_> {
    /// The name of the object member at header `offset`: `archive(member)`,
    /// which stays the same when the archive is rebuilt around it.
    pub fn object_name(&self, archive: &std::path::Path, offset: u64) -> String {
        if self.lazy_object {
            return bald_input_name::stable_input_name(&bald_input_file_name::of_path(archive)).into_owned();
        }
        // A walked archive leaves a name members share empty; one read
        // lazily names each member by its own name, as lld does.
        let name = self.members.get(offset).map(|(_, name)| name).filter(|name| !name.is_empty());
        match name {
            Some(name) => format!("{}({name})", bald_input_file_name::of_path(archive)),
            None => format!("{}(member at {offset:#x})", bald_input_file_name::of_path(archive)),
        }
    }
}

#[derive(Clone, Default)]
pub struct ArchiveSymbols {
    pub defined: Vec<usize>,
    pub undefined: Vec<usize>,
    pub weak_indices: Vec<usize>,
    /// IDs of the `weak_indices` names, interned when first needed so
    /// default-library restarts keep the original interning order.
    pub weak_ids: bald_par::Once<Vec<usize>>,
    /// Whether the object has `/ALTERNATENAME` directives.
    pub alternate_names: bool,
    /// Deferred LLD export directives, separate from ordinary references.
    pub exports: bool,
}

impl archive_extract::SymbolIds for ArchiveSymbols {
    fn additional_defined(&self) -> &[usize] {
        self.weak_ids.get().map_or(&[], Vec::as_slice)
    }
    fn defined(&self) -> &[usize] {
        &self.defined
    }
    fn undefined(&self) -> &[usize] {
        &self.undefined
    }
}

/// Input slots are append-only during default-library discovery. Cache only
/// immutable metadata: every restart still constructs a fresh resolution graph
/// in command-line order, including weak aliases and first-definition choices.
///
/// `non_exhaustive`: other crates start from `default()` and match with `..`.
#[derive(Default)]
#[non_exhaustive]
pub struct ExtractionCache<'a> {
    pub loaded: loaded::Loaded<'a>,
    pub archive_origins: rustc_hash::FxHashMap<std::path::PathBuf, u32>,
    pub scan_groups: rustc_hash::FxHashMap<usize, u32>,
    /// Parallel to GNU explicit exports: each DEF request's input slot.
    pub gnu_export_slots: Vec<usize>,
    /// GNU scan events indexed by object load order, retained across LTO.
    pub gnu_member_events: Vec<u64>,
    /// Validated identical native COFF bytes; distinct files retain their identities.
    pub same_bytes: rustc_hash::FxHashMap<usize, usize>,
    /// The imports of libraries loaded whole, which define their names when
    /// the walk reads the library; after codegen, all the link's imports.
    pub eager_imports: Vec<coff_archive::ShortImport>,
    /// Codegen is done: `eager_imports` were chosen before this walk.
    pub imports_chosen: bool,
    /// LLD optional roots run after export and alternate-name closure.
    pub optional_roots: Vec<Vec<u8>>,
    /// GNU: names a script assigns (not PROVIDE), defined before any archive
    /// member is chosen, as ld's open_input_bfds folds the assignments.
    pub script_defined: Vec<Vec<u8>>,
    /// Optional requests activated while undefined are GC roots after selection.
    pub optional_gc_roots: std::collections::BTreeSet<Vec<u8>>,
    /// Committed before codegen: later generated definitions cannot unload them.
    pub retained_native_members: Vec<(MemberKey, ParsedCoff<'a>)>,
    pub names: ArchiveNames<'a>,
    pub indexed_inputs: usize,
    pub object_slots: Vec<usize>,
    pub bitcode_slots: Vec<usize>,
    pub definers: Vec<Option<(usize, u64)>>,
    /// Parallel to `definers`: the name's position in its definer's `index`.
    pub definer_ranks: Vec<u32>,
    pub archives: rustc_hash::FxHashMap<usize, CachedArchive<'a>>,
    pub symbols: SymbolCache<'a>,
    pub objects: rustc_hash::FxHashMap<ObjectKey, ParsedCoff<'a>>,
    pub missing_definers: rustc_hash::FxHashSet<usize>,
    /// A later library can introduce a decorated spelling not yet indexed.
    pub pending_export_mangles: bool,
    /// Optional directive targets demanded by the current extraction frontier.
    pub active_alias_targets: rustc_hash::FxHashSet<usize>,
    pub aliases: aliases::ScannedAliases,
    pub completed: Option<CompletedExtraction<'a>>,
    /// `--wrap`: each archive member's bytes with its references renamed, or `None` to keep them.
    pub rewrite_member: Option<&'a MemberRewrite<'a>>,
    /// An ARM64EC link: a library name whose other ARM64EC spelling another library offers is not offered.
    pub arm64ec: bool,
    /// The last round's GNU provider candidates and auto-import aliases, with the archive and `__imp_` name counts.
    pub provider_candidates: Option<(usize, Arc<ProviderCandidates>)>,
    pub provider_entries: ProviderEntries,
    pub import_aliases: Option<(usize, Vec<(usize, usize)>)>,
    /// Each archive's `main`-family spellings, by slot, for entry inference.
    pub entry_archives: rustc_hash::FxHashMap<usize, [bool; 4]>,
    /// A retry's recorded selection facts: unchanged members replay them.
    pub replay: Option<Box<dyn bald_pe_symbol_plan::RecordedMembers<'a> + 'a>>,
    /// lld-link mode: how many leading objects loaded before the entry root, and the libraries read by then.
    pub stage_one: Option<(usize, Vec<usize>)>,
    pub deferred_libraries: rustc_hash::FxHashSet<usize>,
    /// Where to offer each object's types as it is parsed, if they are wanted.
    pub types_ahead: Option<Arc<bald_pdb_type_facts::ahead::Queue<'a>>>,
}

impl<'a> ExtractionCache<'a> {
    /// Use what was parsed as it was loaded.
    pub fn keep_loaded(&mut self, mut loaded: loaded::Loaded<'a>) {
        self.symbols.plans = std::mem::take(&mut loaded.plans);
        self.loaded = loaded;
    }
}

impl<'a> ExtractionCache<'a> {
    /// Restart resolution after adding synthetic inputs or replacing codegen.
    /// Retain input policy and members committed by codegen; rebuild indexes.
    pub fn reset(&mut self) {
        *self = Self {
            archive_origins: take(&mut self.archive_origins),
            scan_groups: take(&mut self.scan_groups),
            gnu_export_slots: take(&mut self.gnu_export_slots),
            gnu_member_events: take(&mut self.gnu_member_events),
            same_bytes: take(&mut self.same_bytes),
            eager_imports: take(&mut self.eager_imports),
            imports_chosen: self.imports_chosen,
            optional_roots: take(&mut self.optional_roots),
            script_defined: take(&mut self.script_defined),
            optional_gc_roots: take(&mut self.optional_gc_roots),
            retained_native_members: take(&mut self.retained_native_members),
            rewrite_member: self.rewrite_member,
            arm64ec: self.arm64ec,
            ..Self::default()
        };
    }
    pub fn reset_after_lto(
        &mut self,
        objects: &[ParsedCoff<'a>],
        imports: &[coff_archive::ShortImport],
        native: impl Fn(&[u8]) -> bool,
    ) {
        // Optional includes already ran against the selected IR symbols, and
        // codegen can satisfy their callers, so replaying them must not pull a
        // competing member. Keep unresolved requests for later default libraries.
        if !self.optional_roots.is_empty() {
            let mut pending: rustc_hash::FxHashSet<&[u8]> = self.optional_roots.iter().map(Vec::as_slice).collect();
            for object in objects.iter().filter(|object| !native(object.data)) {
                for symbol in object.symbols.iter() {
                    if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && (symbol.section_number != IMAGE_SYM_UNDEFINED || symbol.value != 0)
                    {
                        pending.remove(object.symbol_name(&symbol));
                    }
                }
                if pending.is_empty() {
                    break;
                }
            }
            let unresolved: Vec<_> =
                self.optional_roots.iter().filter(|name| pending.contains(name.as_slice())).cloned().collect();
            self.optional_roots = unresolved;
        }
        // This join runs only after successful codegen. Speculative parses
        // never match an Arc in the extractor's actual ordered result.
        let selected: rustc_hash::FxHashSet<_> = objects.iter().filter(|o| native(o.data)).map(Arc::as_ptr).collect();
        let locations: rustc_hash::FxHashMap<_, _> = self
            .objects
            .iter()
            .filter_map(|(&key, object)| {
                let member = key.member()?;
                let pointer = Arc::as_ptr(object);
                selected.contains(&pointer).then_some((pointer, member))
            })
            .collect();
        self.retained_native_members =
            objects.iter().filter_map(|o| locations.get(&Arc::as_ptr(o)).map(|loc| (*loc, Arc::clone(o)))).collect();
        self.eager_imports = imports.to_vec();
        self.imports_chosen = true;
        self.reset();
    }
}

pub type MemberRewrite<'a> = dyn Fn(&'a [u8]) -> Option<&'a [u8]> + Sync + 'a;

pub struct CompletedExtraction<'a> {
    pub entry: String,
    pub eager_count: usize,
    pub objects: Vec<ParsedCoff<'a>>,
    pub imports: Vec<coff_archive::ShortImport>,
}

pub fn cached_archive_symbols<'a>(
    object: &coff::CoffObject<'a>,
    key: ObjectKey,
    names: &mut ArchiveNames<'a>,
    cache: &mut SymbolCache<'a>,
    gnu: bool,
) -> Arc<ArchiveSymbols> {
    if let Some(symbols) = cache.summaries.get(&key) {
        return symbols.clone();
    }
    let symbols = match cache.planned.remove(&key) {
        // Names the plan already found keep their IDs; intern the rest in
        // order, exactly as planning at selection time would.
        Some(mut planned) => {
            let weak = std::mem::take(&mut planned.weak);
            let symbols = planned.finish(object, names.table(), |name, key| names.intern_keyed(name.clone(), key));
            // A replayed member's weak aliases, as its load would intern them.
            if !weak.is_empty() {
                let weak = weak.iter().map(|&(name, id)| id.unwrap_or_else(|| names.intern(name)));
                let _ = symbols.weak_ids.set(weak.collect());
            }
            symbols
        }
        None => {
            let plan = SymbolPlan::new(object, gnu);
            let ids: Vec<usize> = plan.names.iter().map(|name| names.intern_cow(name.clone())).collect();
            record_name_ids(object, &plan.symbols, &ids, names.table());
            plan_symbols(plan, &ids)
        }
    };
    let symbols = Arc::new(symbols);
    cache.summaries.insert(key, symbols.clone());
    symbols
}

/// Record on `object` its external symbols' `ids`, in name table `table`
/// (`symbols` says which symbol each plan name is).
fn record_name_ids(object: &coff::CoffObject<'_>, symbols: &[u32], ids: &[usize], table: u64) {
    if symbols.is_empty() || object.name_ids(table).is_some() {
        return;
    }
    let mut by_symbol = vec![u32::MAX; object.symbols.len()].into_boxed_slice();
    for (&symbol, &id) in symbols.iter().zip(ids) {
        if let Some(slot) = by_symbol.get_mut(symbol as usize) {
            *slot = u32::try_from(id).unwrap_or(u32::MAX);
        }
    }
    object.set_name_ids(table, by_symbol);
}

/// `cached_archive_symbols` for each object in order, interning every
/// uncached object's names in one parallel batch with the same IDs.
pub fn cached_archive_symbols_all<'a>(
    par: &bald_par::Par,
    objects: &[(&coff::CoffObject<'a>, ObjectKey)],
    names: &mut ArchiveNames<'a>,
    cache: &mut SymbolCache<'a>,
    gnu: bool,
) -> Vec<Arc<ArchiveSymbols>> {
    // Each new object's plan, its names and what they are read for apart:
    // those go into the batch.
    let (plans, batch): (Vec<_>, Vec<HashedNames<'a>>) = par
        .iter(objects)
        .map(|&(object, key)| {
            if cache.summaries.contains_key(&key) || cache.planned.contains_key(&key) {
                return (None, HashedNames::default());
            }
            let (mut plan, hashed) = cache.plans.take(object).unwrap_or_else(|| {
                let plan = SymbolPlan::new(object, gnu);
                let hashed = plan.names.iter().map(|name| bald_pe_archive_names::Hashed::new(name)).collect();
                (plan, hashed)
            });
            let names = std::mem::take(&mut plan.names);
            (Some(plan), (names, hashed))
        })
        .unzip();
    let ids = names.intern_lists(par, batch);
    let mut rest = &ids[..];
    let planned: Vec<_> = (plans.into_iter().zip(objects))
        .filter_map(|(plan, &(object, key))| {
            let plan = plan?;
            let ids = rest.split_off(..plan.defined.len()).expect("each planned name was interned");
            Some((plan, ids, object, key))
        })
        .collect();
    let table = names.table();
    let summaries: Vec<_> = par
        .into_iter(planned)
        .map(|(plan, ids, object, key)| {
            record_name_ids(object, &plan.symbols, ids, table);
            (key, Arc::new(plan_symbols(plan, ids)))
        })
        .collect();
    cache.summaries.extend(summaries);
    objects.iter().map(|&(object, key)| cached_archive_symbols(object, key, names, cache, gnu)).collect()
}

/// Per-object symbol summaries, plus plans made ahead of selection.
#[derive(Default)]
pub struct SymbolCache<'a> {
    plans: loaded::Plans<'a>,
    summaries: rustc_hash::FxHashMap<ObjectKey, Arc<ArchiveSymbols>>,
    pub planned: rustc_hash::FxHashMap<ObjectKey, PlannedSymbols<'a>>,
}
impl SymbolCache<'_> {
    /// Keep a summary made without parsing, as for a replayed member.
    pub fn insert(&mut self, key: ObjectKey, symbols: Arc<ArchiveSymbols>) {
        self.summaries.insert(key, symbols);
    }
    /// The summary of the member or object at `key`, once it was loaded.
    pub fn summary(&self, key: ObjectKey) -> Option<&Arc<ArchiveSymbols>> {
        self.summaries.get(&key)
    }
}

/// A member's symbols with the IDs its names already had when it was
/// planned, all made by the thread that parsed it; `usize::MAX` stands for
/// the names in `unknown`, which selection interns. Names cannot lose IDs, so
/// the others stay valid until then.
pub struct PlannedSymbols<'a> {
    symbols: ArchiveSymbols,
    /// Each symbol's name ID, for `CoffObject::set_name_ids`.
    by_symbol: Box<[u32]>,
    unknown: Vec<Unknown<'a>>,
    /// A replayed member's weak aliases' names (its plan has no indices), with the IDs its record gave.
    weak: Vec<(&'a [u8], Option<usize>)>,
}
/// A name without an ID: entry `at` of the defined or undefined names, and
/// its symbol (`u32::MAX` if none).
struct Unknown<'a> {
    name: std::borrow::Cow<'a, [u8]>,
    key: u128,
    defined: bool,
    at: usize,
    symbol: u32,
}
impl<'a> PlannedSymbols<'a> {
    pub fn new(object: &coff::CoffObject<'a>, names: &ArchiveNames<'a>, gnu: bool) -> Self {
        Self::from_plan(SymbolPlan::new(object, gnu), Vec::new(), Vec::new(), names, object.symbols.len())
    }
    /// A plan made elsewhere, as for a replayed member with its `weak`
    /// aliases, given the `ids` a record gave its names (or none): only the
    /// others are hashed and looked up.
    pub fn from_plan(
        plan: SymbolPlan<'a>,
        weak: Vec<(&'a [u8], Option<usize>)>,
        ids: Vec<Option<usize>>,
        names: &ArchiveNames<'a>,
        symbol_count: usize,
    ) -> Self {
        let mut by_symbol = vec![u32::MAX; if plan.symbols.is_empty() { 0 } else { symbol_count }].into_boxed_slice();
        let mut symbols = ArchiveSymbols {
            weak_indices: plan.weak_indices,
            alternate_names: plan.alternate_names,
            exports: plan.exports,
            ..Default::default()
        };
        let mut unknown = Vec::new();
        let mut place = |index: usize, id: Option<usize>, key: u128| {
            let (name, defined) = (&plan.names[index], plan.defined[index]);
            let symbol = plan.symbols.get(index).copied().unwrap_or(u32::MAX);
            let list = if defined { &mut symbols.defined } else { &mut symbols.undefined };
            if let Some(id) = id {
                list.push(id);
                if let Some(slot) = by_symbol.get_mut(symbol as usize) {
                    *slot = u32::try_from(id).unwrap_or(u32::MAX);
                }
            } else {
                unknown.push(Unknown { name: name.clone(), key, defined, at: list.len(), symbol });
                list.push(usize::MAX);
            }
        };
        if ids.is_empty() {
            let keys: Vec<u128> = plan.names.iter().map(|name| ArchiveNames::key(name)).collect();
            names.lookup_each(&keys, |index, id| place(index, id, keys[index]));
        } else {
            for (index, name) in plan.names.iter().enumerate() {
                match ids.get(index).copied().flatten() {
                    Some(id) => place(index, Some(id), 0),
                    None => {
                        let key = ArchiveNames::key(name);
                        place(index, names.lookup_key(key), key);
                    }
                }
            }
        }
        Self { symbols, by_symbol, unknown, weak }
    }
    /// What it says besides the IDs that are not known yet.
    pub fn symbols(&self) -> &ArchiveSymbols {
        &self.symbols
    }
    /// The names that had no IDs when it was planned.
    pub fn unknown_names(&self) -> impl Iterator<Item = &std::borrow::Cow<'a, [u8]>> {
        self.unknown.iter().map(|unknown| &unknown.name)
    }
    /// The symbols of `object`, whose name IDs in `table` it also records,
    /// with `id` giving those of the names that had none, by their keys.
    pub fn finish(
        self,
        object: &coff::CoffObject<'_>,
        table: u64,
        mut id: impl FnMut(&std::borrow::Cow<'a, [u8]>, u128) -> usize,
    ) -> ArchiveSymbols {
        let Self { mut symbols, mut by_symbol, unknown, .. } = self;
        for Unknown { name, key, defined, at, symbol } in &unknown {
            let id = id(name, *key);
            let list = if *defined { &mut symbols.defined } else { &mut symbols.undefined };
            list[*at] = id;
            if let Some(slot) = by_symbol.get_mut(*symbol as usize) {
                *slot = u32::try_from(id).unwrap_or(u32::MAX);
            }
        }
        if !by_symbol.is_empty() && object.name_ids(table).is_none() {
            object.set_name_ids(table, by_symbol);
        }
        symbols
    }
    /// Referenced names that already have IDs; only those can have definers.
    pub fn known_references(&self) -> impl Iterator<Item = usize> + '_ {
        self.symbols.undefined.iter().copied().filter(|&id| id != usize::MAX)
    }
}

/// `plan`'s names, given their `ids`, as extraction's symbol summary.
pub fn plan_symbols(plan: SymbolPlan<'_>, ids: &[usize]) -> ArchiveSymbols {
    let mut symbols = ArchiveSymbols {
        weak_indices: plan.weak_indices,
        alternate_names: plan.alternate_names,
        exports: plan.exports,
        ..Default::default()
    };
    for (&id, defined) in ids.iter().zip(plan.defined) {
        if defined {
            symbols.defined.push(id);
        } else {
            symbols.undefined.push(id);
        }
    }
    symbols
}
