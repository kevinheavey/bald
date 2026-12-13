//! Input facts used to seed archive extraction.
pub mod roots;
use bald_elf_abi::Sym;
use bald_elf_types::STB_WEAK;
use bald_input_name::NameHashKeys;
use bald_input_types::{GsymMeta, LazySym, ObjectFile};
use bald_resolve_extract_queue::{QueueEntry, QueueWriter};
use bald_resolve_extract_shadows::common_names::Names;
use bald_resolve_extract_types::demand::Hit;
use bald_resolve_lazy_providers::MemberIndex;
use bald_resolve_lazy_table::{Definition, EntryRef, LazyMatch, LazyTable};
use bald_resolve_types::{name_confirm, name_hash};
use rayon::prelude::*;
#[derive(Clone, Copy)]
pub struct DefinitionSeed<'table> {
    pub symbol: u32,
    pub reference: bool,
    pub target: &'table std::sync::atomic::AtomicU8,
    pub state: Definition,
}
impl<'table> DefinitionSeed<'table> {
    pub fn new(target: LazyMatch<'table>, state: Definition) -> Self {
        Self { symbol: 0, reference: false, target: target.state, state }
    }
    /// A shared definition, bound only by default-visibility references.
    fn shared(lazy: &'table LazyTable, target: EntryRef<'table>, state: Definition) -> Self {
        Self { symbol: 0, reference: false, target: target.shared_state(lazy), state }
    }
    pub fn read_at(&self, input: usize) -> bald_resolve_extract_queue::ReadDefinition<'table> {
        bald_resolve_extract_queue::ReadDefinition {
            input,
            symbol: self.symbol,
            state: self.target,
            value: self.state,
            reference: self.reference,
        }
    }
    pub fn ordered<const REFERENCE: bool>(mut self, symbol: u32) -> Self {
        let reference = REFERENCE;
        self.symbol = symbol;
        self.reference = reference;
        self
    }
    /// Raise the name's state to this definition's. Files apply theirs
    /// concurrently, and two may define one name: an atomic maximum, as a
    /// load then a store could leave the weaker of two racing states.
    #[inline]
    pub fn apply(&self) {
        self.target.fetch_max(self.state as u8, std::sync::atomic::Ordering::Relaxed);
    }
}
/// Globals one task scans for archive hits; larger objects are split.
const SEED_CHUNK: usize = 1 << 15;
#[derive(Default)]
pub struct FileSeed<'link, 'table> {
    pub ordered_dso: Vec<DefinitionSeed<'table>>,
    pub definitions: Vec<DefinitionSeed<'table>>,
    pub weak_undefined: Vec<EntryRef<'table>>,
    /// Rare non-default-visibility references keep LLD's name local.
    pub local_undefined: Option<Box<Vec<EntryRef<'table>>>>,
    /// GNU archive-map history, or LLD weak preservation for DSO references.
    pub track_weak: bool,
    trace: bool,
    queue: Vec<QueueEntry<'table>>,
    /// Lockstep with `queue`, and populated only under --why-extract.
    names: Vec<&'link [u8]>,
    /// Later regular definitions settle references instead of extracting.
    pub shadows: Vec<EntryRef<'table>>,
    /// Names this input defines strongly enough to stop COMMON upgrades:
    /// regular definitions and initialized, strong data from a GNU DSO.
    pub strong_shadows: Vec<EntryRef<'table>>,
    /// Conditional DSO definitions: earlier references retain the library
    /// before archive providers; later demand must come from code generation.
    /// The flag marks a plain default-version alias without a second DSO scan.
    pub codegen_shadows: Vec<(EntryRef<'table>, bool)>,
    pub dso: bool,
    /// The input is a shared library linked --as-needed: its references
    /// extract members only once something before it needs the library.
    pub as_needed: bool,
    /// Commons after their first provider, settled once all inputs are known.
    pub late_commons: Vec<(EntryRef<'table>, &'link [u8])>,
    /// Archive upgrades raised after earlier references queue their lookups.
    pub deferred_commons: Vec<DefinitionSeed<'table>>,
    /// Native reference, COMMON or definition facts for `DemandScan` names.
    pub demand_hits: Vec<Hit>,
}
impl<'link, 'table> FileSeed<'link, 'table> {
    /// Choose reporting once, including for later expressions and LTO replay.
    #[inline]
    pub fn new(trace: bool) -> Self {
        Self { trace, ..Self::default() }
    }

    #[inline]
    pub fn queue(&self) -> &[QueueEntry<'table>] {
        &self.queue
    }

    #[inline]
    pub fn names(&self) -> &[&'link [u8]] {
        &self.names
    }

    /// Only the seed can pair a mutable queue with its trace column.
    ///
    /// ```compile_fail,E0616
    /// use bald_resolve_extract_seed_inputs::FileSeed;
    /// fn unpair(seed: &mut FileSeed<'_, '_>) {
    ///     seed.names.clear();
    /// }
    /// ```
    #[inline]
    pub fn writer(&mut self) -> QueueWriter<'_, 'table, &'link [u8]> {
        QueueWriter::new(&mut self.queue, self.trace.then_some(&mut self.names))
    }

    /// Borrow both DSO outputs together for recording and weak filtering.
    #[inline]
    pub fn dso_writer(&mut self) -> (&mut Vec<DefinitionSeed<'table>>, QueueWriter<'_, 'table, &'link [u8]>) {
        (&mut self.ordered_dso, QueueWriter::new(&mut self.queue, self.trace.then_some(&mut self.names)))
    }

    pub fn block_backward(&mut self, lazy: &LazyTable, file: usize) {
        for entry in &mut self.queue {
            entry.blocked |= !entry.upgrade_common && lazy.order().backward(entry.target(), file);
        }
    }

    /// Adjust only provider and visibility facts. The entry and name stay paired.
    pub fn localize(&mut self, lazy: &LazyTable, file: usize, boundary: impl Fn(usize) -> Option<(usize, bool)>) {
        for queued in &mut self.queue {
            let Some((boundary, displaced)) = boundary(queued.entry.key()) else {
                continue;
            };
            if lazy.order().precedes(file, boundary) || queued.upgrade_common {
                continue;
            }
            queued.local = true;
            if displaced {
                if let Some(member) = lazy.pick_after(queued.entry, boundary) {
                    queued.member = Some(member);
                    queued.fallback = member;
                    queued.after_provider = lazy.order().precedes(member.index(), file);
                } else {
                    queued.blocked = true;
                }
            }
        }
    }

    /// Leave COMMON upgrades in place and pass ordinary references to codegen.
    pub fn take_references(&mut self, mut visit: impl FnMut(QueueEntry<'table>, &'link [u8])) {
        let names = std::mem::take(&mut self.names);
        let entries = std::mem::take(&mut self.queue);
        let mut writer = self.writer();
        for (slot, entry) in entries.into_iter().enumerate() {
            if entry.upgrade_common {
                writer.push(entry, || names[slot]);
            } else {
                visit(entry, names.get(slot).copied().unwrap_or_default());
            }
        }
    }

    /// Append a later symbol range's object hits, keeping symbol order.
    fn append_symbol_hits(&mut self, mut part: Self) {
        debug_assert_eq!(self.trace, part.trace);
        self.queue.append(&mut part.queue);
        self.names.append(&mut part.names);
        self.definitions.append(&mut part.definitions);
        self.weak_undefined.append(&mut part.weak_undefined);
        self.shadows.append(&mut part.shadows);
        self.strong_shadows.append(&mut part.strong_shadows);
        self.late_commons.append(&mut part.late_commons);
        self.deferred_commons.append(&mut part.deferred_commons);
        if let Some(mut local) = part.local_undefined {
            self.local_undefined.get_or_insert_with(Default::default).append(&mut local);
        }
        debug_assert!(part.ordered_dso.is_empty() && part.codegen_shadows.is_empty() && part.demand_hits.is_empty());
    }
}

/// Cache the mode once per scanned range. A borrow of just the queue would
/// exclude the COMMON and definition handlers that also need the seed.
struct Scan<'a, 'link, 'table> {
    seed: &'a mut FileSeed<'link, 'table>,
    trace: bool,
}
impl<'a, 'link, 'table> Scan<'a, 'link, 'table> {
    fn new(seed: &'a mut FileSeed<'link, 'table>) -> Self {
        Self { trace: seed.trace, seed }
    }

    #[inline]
    fn push(&mut self, entry: QueueEntry<'table>, name: &'link [u8]) {
        QueueWriter::new(&mut self.seed.queue, self.trace.then_some(&mut self.seed.names)).push(entry, || name);
    }
}
#[expect(clippy::too_many_arguments, reason = "object scanning keeps position, hash and rename inputs explicit")]
pub fn collect_object_seed<'link, 'table, const SPARC: bool, R>(
    par: &bald_par::Par,
    name_hash_keys: &NameHashKeys,
    file_index: usize,
    object: &ObjectFile<'link>,
    lazy: &'table LazyTable,
    rename: &R,
    has_wrap: bool,
    seed: &mut FileSeed<'link, 'table>,
) where
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
{
    let first_global = object.first_global.min(object.symbols.len());
    if object.versioned_globals {
        define_default_versions(name_hash_keys, file_index, object, first_global, lazy, seed);
    }
    let metadata = object.gsym_meta_all();
    if !has_wrap {
        // Drive the ordinary path from compact metadata. Most symbols die at
        // the Bloom before the larger Sym and string-table streams are read.
        let scan = |range: std::ops::Range<usize>, seed: &mut FileSeed<'link, 'table>| {
            let mut hits = Scan::new(seed);
            for index in range {
                let hash = match metadata.get(index) {
                    Some(meta) => meta.h,
                    None => object.sym_name_hashed2_at(name_hash_keys, first_global + index).1,
                };
                if !lazy.may_contain(hash) {
                    continue;
                }
                let symbol = &object.symbols[first_global + index];
                let (name, hash, confirm) = object.sym_name_hashed2_at(name_hash_keys, first_global + index);
                let Some(target) = lazy.entry(hash, confirm, name.len()) else {
                    continue;
                };
                record_object_hit::<SPARC>(lazy, file_index, symbol, name, target, &mut hits);
            }
        };
        let globals = object.symbols.len() - first_global;
        if globals <= SEED_CHUNK {
            scan(0..globals, seed);
            return;
        }
        // One object can carry most of a link's references (rustc's
        // symbols.o names every export of a dylib): scan it in chunks and
        // append their seeds in symbol order, as one pass would have.
        let (track_weak, trace) = (seed.track_weak, seed.trace);
        let chunks: Vec<FileSeed<'link, 'table>> = {
            par.into_iter(0..globals.div_ceil(SEED_CHUNK))
                .map(|chunk| {
                    let mut part = FileSeed { track_weak, trace, ..Default::default() };
                    scan(chunk * SEED_CHUNK..((chunk + 1) * SEED_CHUNK).min(globals), &mut part);
                    part
                })
                .collect()
        };
        for part in chunks {
            seed.append_symbol_hits(part);
        }
        return;
    }
    let mut hits = Scan::new(seed);
    for index in 0..object.symbols.len() - first_global {
        let symbol = &object.symbols[first_global + index];
        let (mut name, mut hash, mut confirm) = object.sym_name_hashed2_at(name_hash_keys, first_global + index);
        if symbol.is_undef()
            && let Some(renamed) = rename(name)
        {
            name = renamed;
            hash = name_hash(renamed);
            confirm = name_confirm(name_hash_keys, renamed);
        }
        if !lazy.may_contain(hash) {
            continue;
        }
        let Some(target) = lazy.entry(hash, confirm, name.len()) else {
            continue;
        };
        record_object_hit::<SPARC>(lazy, file_index, symbol, name, target, &mut hits);
    }
}

/// A default-version definition (`foo@@V`, as `.symver` leaves it) also
/// defines plain `foo`, as in GNU ld and lld: an object defining it does not
/// extract an archive's `foo` for its own or another input's reference.
#[cold]
fn define_default_versions<'table>(
    name_hash_keys: &NameHashKeys,
    file_index: usize,
    object: &ObjectFile<'_>,
    first_global: usize,
    lazy: &'table LazyTable,
    seed: &mut FileSeed<'_, 'table>,
) {
    for symbol in &object.symbols[first_global..] {
        if symbol.is_undef() || symbol.is_common() {
            continue;
        }
        let name = object.sym_name(symbol);
        let Some(at) = name.windows(2).position(|pair| pair == b"@@") else {
            continue;
        };
        let Some(target) = lazy.entry_by_name(name_hash_keys, &name[..at]) else {
            continue;
        };
        let state = if symbol.binding() == STB_WEAK { Definition::Weak } else { Definition::Real };
        define(lazy, file_index, target, state, seed);
    }
}

/// A reference from the shared library at position `file`.
pub fn dso_reference<'table>(lazy: &'table LazyTable, target: EntryRef<'table>, file: usize) -> QueueEntry<'table> {
    let entry = QueueEntry::reference_from(lazy, target, file);
    QueueEntry { blocked: lazy.order().blocks_from_dso(entry.target(), file), ..entry }
}

#[inline(always)]
fn record_object_hit<'link, 'table, const SPARC: bool>(
    lazy: &'table LazyTable,
    file_index: usize,
    symbol: &Sym,
    name: &'link [u8],
    target: EntryRef<'table>,
    hits: &mut Scan<'_, 'link, 'table>,
) {
    if SPARC && symbol.sym_type() == 13 {
        return;
    }
    if symbol.is_undef() {
        if symbol.binding() != STB_WEAK {
            // Only a definition in the output satisfies a reference with a
            // non-default visibility.
            if symbol.st_other & 3 != 0 && hits.seed.track_weak && lazy.order().is_lld() {
                hits.seed.local_undefined.get_or_insert_with(Default::default).push(target);
            }
            let entry =
                QueueEntry { local: symbol.st_other & 3 != 0, ..QueueEntry::reference_from(lazy, target, file_index) };
            hits.push(entry, name);
        } else {
            weak_reference(lazy, file_index, target, symbol.st_other & 3 != 0, hits.seed);
        }
    } else if symbol.is_common() {
        common(lazy, file_index, target, name, hits);
    } else {
        let state = if symbol.binding() == STB_WEAK { Definition::Weak } else { Definition::Real };
        define(lazy, file_index, target, state, hits.seed);
    }
}

fn weak_reference<'table>(
    lazy: &LazyTable,
    file: usize,
    target: EntryRef<'table>,
    local: bool,
    seed: &mut FileSeed<'_, 'table>,
) {
    if local && lazy.order().is_lld() && seed.track_weak {
        seed.local_undefined.get_or_insert_with(Default::default).push(target);
    }
    if seed.track_weak
        && if lazy.order().is_lld() {
            lazy.order().precedes(file, target.as_match(lazy).member.index())
        } else {
            target.state_and_members(lazy).2.is_some()
        }
    {
        seed.weak_undefined.push(target);
    }
}

/// An object's definition of a name an archive provides. One that follows
/// the first provider acts as a later shared library's does (a shadow):
/// GNU ld and lld still extract the member for a reference
/// read before the definition, which then wins (strong), loses (weak), or
/// collides with it, so only references read after it bind to it.
#[inline(always)]
fn define<'table>(
    lazy: &'table LazyTable,
    file_index: usize,
    target: EntryRef<'table>,
    state: Definition,
    seed: &mut FileSeed<'_, 'table>,
) {
    let target_match = target.as_match(lazy);
    if state == Definition::Real && lazy.order().upgrades_commons() {
        seed.strong_shadows.push(target);
    }
    if file_index < target_match.member.index() {
        seed.definitions.push(DefinitionSeed::new(target_match, state));
    } else {
        seed.shadows.push(target);
    }
}

/// COMMON upgrades accept native strong definitions or GNU plugin IR definitions.
/// An earlier archive is eligible only if GNU scans it again after this input.
#[inline(always)]
fn common<'link, 'table>(
    lazy: &'table LazyTable,
    file_index: usize,
    target: EntryRef<'table>,
    name: &'link [u8],
    hits: &mut Scan<'_, 'link, 'table>,
) {
    if file_index > target.as_match(lazy).member.index() {
        hits.seed.late_commons.push((target, name));
        return;
    }
    upgrade(lazy, target, None, name, hits);
}

#[inline(always)]
pub fn upgrade_common<'link, 'table>(
    lazy: &'table LazyTable,
    target: EntryRef<'table>,
    member: Option<MemberIndex>,
    name: &'link [u8],
    seed: &mut FileSeed<'link, 'table>,
) {
    upgrade(lazy, target, member, name, &mut Scan::new(seed));
}

#[inline(always)]
fn upgrade<'link, 'table>(
    lazy: &'table LazyTable,
    target: EntryRef<'table>,
    member: Option<MemberIndex>,
    name: &'link [u8],
    hits: &mut Scan<'_, 'link, 'table>,
) {
    let definition = DefinitionSeed::new(target.as_match(lazy), Definition::Common);
    let mut upgrade = QueueEntry::new::<true>(lazy, target);
    if member.is_some() {
        upgrade.member = member;
        hits.seed.deferred_commons.push(definition);
    } else {
        hits.seed.definitions.push(definition);
    }
    // A COMMON-only or weak-only archive has nothing to upgrade a GNU COMMON.
    upgrade.blocked |= !lazy.order().is_lld() && upgrade.member.is_none();
    hits.push(upgrade, name);
}

#[expect(clippy::too_many_arguments, reason = "summary scanning keeps independent hash and rename inputs explicit")]
pub fn collect_summary_seed<'link, 'table, R>(
    name_hash_keys: &NameHashKeys,
    file_index: usize,
    symbols: &[LazySym<'link>],
    metadata: &[GsymMeta],
    lazy: &'table LazyTable,
    rename: &R,
    has_wrap: bool,
    plugin: bool,
    seed: &mut FileSeed<'link, 'table>,
) where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
{
    let mut hits = Scan::new(seed);
    debug_assert_eq!(symbols.len(), metadata.len());
    for (symbol, meta) in symbols.iter().zip(metadata) {
        if meta.flags & GsymMeta::REGISTER_REFERENCE != 0 {
            continue;
        }
        if meta.flags & GsymMeta::DEFAULT_VERSION != 0
            && let Some(at) = symbol.name().windows(2).position(|pair| pair == b"@@")
            && let Some(target) = lazy.entry_by_name(name_hash_keys, &symbol.name()[..at])
        {
            let state = if matches!(symbol, LazySym::Def(_)) { Definition::Weak } else { Definition::Real };
            define(lazy, file_index, target, state, hits.seed);
        }
        if !hits.seed.track_weak && matches!(symbol, LazySym::WeakUndef(_)) {
            continue;
        }
        let mut name = symbol.name();
        let target = if has_wrap
            && matches!(symbol, LazySym::StrongUndef(_))
            && let Some(renamed) = rename(name)
        {
            name = renamed;
            lazy.entry_by_name(name_hash_keys, name)
        } else {
            lazy.entry(meta.h, meta.c, name.len())
        };
        let Some(target) = target else { continue };
        let local = meta.flags & GsymMeta::LOCAL_REFERENCE != 0;
        // Definitions raise state; references and upgradeable COMMON queue lookups.
        match symbol {
            LazySym::Common(_) => common(lazy, file_index, target, name, &mut hits),
            LazySym::Def(_) => define(lazy, file_index, target, Definition::Weak, hits.seed),
            LazySym::StrongDef(_) => define(lazy, file_index, target, Definition::Real, hits.seed),
            LazySym::WeakUndef(_) => weak_reference(lazy, file_index, target, local, hits.seed),
            LazySym::StrongUndef(_) => {
                let mut queued = QueueEntry::reference_from(lazy, target, file_index);
                queued.local = local;
                if queued.local && hits.seed.track_weak && lazy.order().is_lld() {
                    hits.seed.local_undefined.get_or_insert_with(Default::default).push(target);
                }
                queued.blocked |= plugin && lazy.order().common_backward(queued.target(), file_index);
                hits.push(queued, name);
            }
        }
    }
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn collect_dso_definitions<'link, 'table>(
    par: &bald_par::Par,
    name_hash_keys: &NameHashKeys,
    dso: &bald_dynamic::SharedObject<'link>,
    file_index: usize,
    lazy: &'table LazyTable,
    lld: bool,
    commons: &Names,
    seed: &mut FileSeed<'link, 'table>,
) {
    // With no library references, no extraction can observe an intermediate
    // dynsym state. Publish its definitions at the ordinary input boundary,
    // avoiding an ordinal vector/sort for definition-only providers.
    let ordered = lld && !dso.refs.is_empty();
    let mut record = |target: EntryRef<'table>, name: &[u8], symbol: Option<&bald_dso_definitions::DsoSym<'link>>| {
        if ordered {
            seed.ordered_dso.push(
                DefinitionSeed::shared(lazy, target, Definition::Real)
                    .ordered::<false>(dso.definition_index(symbol.unwrap_or_else(|| dso.defs[name]))),
            );
            return;
        }
        if !lld
            && commons.contains(target.key())
            && dso.definition(name).is_some_and(|symbol| dso.displaces_common(symbol))
        {
            seed.strong_shadows.push(target);
        }
        // A later DSO does not suppress an earlier archive's provider, only
        // the references that follow it. GNU ld drops an --as-needed
        // library's definitions until something before it needs one, so
        // only a library linked unconditionally does that for ordinary
        // references; codegen references follow the plugin rescan order.
        if (!dso.as_needed || lld) && file_index < target.as_match(lazy).member.index() {
            // Ordinary DSO references are settled by any shared definition.
            // COMMON upgrades use the visibility/activation-aware sidecar.
            seed.definitions.push(DefinitionSeed::shared(
                lazy,
                target,
                if lld { Definition::Real } else { Definition::Weak },
            ));
        } else if !dso.as_needed || lld {
            seed.shadows.push(target);
        } else {
            seed.codegen_shadows
                .push((target, symbol.unwrap_or_else(|| dso.defs[name]).version.is_some() && !name.contains(&b'@')));
        }
    };
    // An exact library is probed key by key without building its keys or
    // records; seeds do not depend on the order (ordered ones carry their
    // symbol, the rest only raise states).
    let symbols = dso.defs.key_count();
    if symbols > 0 {
        let probe = |range: std::ops::Range<usize>| {
            let mut hits = Vec::new();
            dso.defs.for_each_key(range, |key, index| {
                if let Some(target) = lazy.entry_by_name(name_hash_keys, key) {
                    hits.push((target, key, index));
                }
            });
            hits
        };
        const CHUNK: usize = 1024;
        let hits: Vec<_> = if bald_performance_policy::extraction::PRODUCTION
            .parallel_dso_seeds(symbols, rayon::current_num_threads())
        {
            par.into_iter(0..symbols.div_ceil(CHUNK))
                .flat_map_iter(|chunk| probe(chunk * CHUNK..symbols.min((chunk + 1) * CHUNK)))
                .collect()
        } else {
            probe(0..symbols)
        };
        for (target, key, index) in hits {
            record(target, key, dso.defs.record(index).copied());
        }
    } else if bald_performance_policy::extraction::PRODUCTION
        .parallel_dso_seeds(dso.defs.len(), rayon::current_num_threads())
    {
        // Parallel probes preserve key order; states are applied in order.
        let names: Vec<_> = dso.defs.keys().copied().collect();
        let targets: Vec<_> = {
            par.iter(&names)
                .with_min_len(1024)
                .filter_map(|name| lazy.entry_by_name(name_hash_keys, name).map(|target| (target, *name)))
                .collect()
        };
        for (target, name) in targets {
            record(target, name, None);
        }
    } else {
        for (&name, &symbol) in dso.defs.iter(par) {
            if let Some(target) = lazy.entry_by_name(name_hash_keys, name) {
                record(target, name, Some(symbol));
            }
        }
    }
}
