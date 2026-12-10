use bald_gc_edges::{GcEdge, GcEdgeTarget, GcFileEdges};
use bald_gc_pre::{GcPre, dense_idx, script_keep_roots};
use bald_gc_start_stop::StartStop;
use bald_gc_start_stop::exports::{dynamic_list_roots, dynamic_reference_roots, exported_section_roots};
use bald_gc_state::{Live, definition_section, group_ring, sweep_pre};
use bald_gc_unwind::{
    ArmedFdeGroup, ArmedFdes, Fde, append_link_order_edges, arm_fdes, expand_live_dependents, live_dependents,
};
use bald_global_record::Definition;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, SectionId, SymbolId};
use bald_parallel_write::prefetch_read;
use bald_resolve_types::{GcParents, Resolution};
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering};
/// Mark state carried across the staged (resolve-overlapped) gc:
/// `gc_early` builds it at the phase2/merge boundary, `gc_drain` runs the
/// fixpoint concurrently with `resolve_finish`, and `gc_finish` applies
/// the rare final-resolution roots and sweeps.
pub struct GcEarly<'link> {
    storage: &'link LinkStorage,
    pre: GcPre<'link>,
    live: Live,
    worklist: Vec<InputSectionId>,
    targets: Vec<&'link [GcTarget]>,
    rings: Vec<Vec<u32>>,
    fdes: ArmedFdes,
    /// Each global's definition section, where a reference resolved it.
    cache: TargetCache<'link>,
    /// The walk's note of each global's section definition's section + 1
    /// (`ResolveMid::def_sections`), or empty.
    def_sections: Vec<u32>,
    /// A lazy mark's first failed relocation table check.
    failure: TableFailure,
}
/// A resolved global edge target. Zero means unresolved; non-zero words pack
/// an [`InputSectionId`] plus one so the hot table stays one `u64` per entry.
#[repr(transparent)]
#[derive(Clone, Copy, bytemuck::Zeroable, bytemuck::Pod)]
struct GcTarget(u64);
impl GcTarget {
    #[inline]
    fn resolved(section: InputSectionId) -> Self {
        Self(((u64::from(section.file().get()) << 32) | u64::from(section.section().get())) + 1)
    }

    #[inline]
    fn section(self) -> Option<InputSectionId> {
        let packed = self.0.checked_sub(1)?;
        Some(InputSectionId::from_u32((packed >> 32) as u32, packed as u32))
    }
}

const _: [(); 8] = [(); std::mem::size_of::<GcTarget>()];

/// Phase-entry proof coupling the validated per-file graph with the target
/// table and the live input collection, so the drain can index unchecked.
#[derive(Clone, Copy)]
struct GcGraphView<'a, 'link> {
    files: &'a [GcFileEdges<'link>],
    targets: &'a [&'link [GcTarget]],
    rings: &'a [Vec<u32>],
    /// With a lazy precompute, a reached ordinary section's targets.
    lazy: Option<Walk<'a>>,
}

/// A lazy precompute's walk: each target of a reached section's relocations
/// (`lazy_targets`).
type Walk<'a> = &'a (dyn Fn(InputSectionId, &mut dyn FnMut(InputSectionId)) + Sync);

/// A global's cache key and definition, by file index and symbol index.
type KeyOf<'r> = &'r (dyn Fn(usize, usize) -> Option<(usize, Definition)> + Sync);

/// The walk of a lazy precompute (`GcPre::lazy`): an ordinary section's
/// relocations, read when the mark reaches it; a global resolves through
/// `key_of` and `cache`, the walk's recorded section first.
fn lazy_targets<'r>(
    files: &'r [FileRef<'_>],
    key_of: KeyOf<'r>,
    cache: &'r TargetCache<'_>,
    (recorded, failure): (&'r [u32], &'r TableFailure),
) -> impl Fn(InputSectionId, &mut dyn FnMut(InputSectionId)) + Sync + 'r {
    move |section, emit| {
        let (file, si) = (section.file(), section.section().index());
        let obj = &files[file.index()];
        if !bald_gc_section_scan::ordinary(obj, si) {
            return;
        }
        let walked = bald_gc_section_scan::edges(obj, si, |edge| match edge.target() {
            GcEdgeTarget::Global(symbol) => {
                let Some((key, def)) = key_of(file.index(), symbol) else { return };
                let target = cache.get(key, || match (recorded.get(key), def) {
                    (Some(&section), Definition::Section(r)) if section != 0 => {
                        Some(InputSectionId::new(r.file, SectionId::from_u32(section - 1)))
                    }
                    _ => definition_section(files, def),
                });
                if let Some(target) = target.section() {
                    emit(target);
                }
            }
            GcEdgeTarget::Local(local) => emit(InputSectionId::new(file, local)),
        });
        // The parse left allocated tables to this walk (as to the eager
        // precompute's): prove each live one as it is read.
        let header = &obj.sections[si];
        let checked = walked.and_then(|walked| {
            if !obj.relas.deferred_checks() || header.sh_flags & bald_elf_types::SHF_ALLOC == 0 {
                return Ok(());
            }
            let table = *obj.relas_for(si)?;
            if table.is_empty() {
                return Ok(());
            }
            bald_input_relocations::check_deferred(obj.name, obj.symbols.len(), table, header.sh_size, walked)
        });
        if let Err(error) = checked {
            let mut first = failure.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            if first.as_ref().is_none_or(|(at, _)| section < *at) {
                *first = Some((section, error));
            }
        }
    }
}

/// The first live section, in input order, whose relocation table failed
/// its check during a lazy mark.
type TableFailure = std::sync::Mutex<Option<(InputSectionId, anyhow::Error)>>;

/// Each referenced global's key and definition in the final resolution;
/// `conditional`: a linker-defined one rejected by a script reads its
/// original definition.
fn resolution_key<'r>(
    files: &'r [FileRef<'_>],
    resolution: &'r Resolution<'_>,
    conditional: bool,
) -> impl Fn(usize, usize) -> Option<(usize, Definition)> + Sync + 'r {
    move |file, symbol| {
        let global = symbol.checked_sub(files[file].first_global)?;
        let global_index = *resolution.file_globals.get(file)?.get(global)?;
        let def = resolution.globals.get(global_index.index())?.def();
        let def = if conditional && matches!(def, Definition::LinkerDefined) {
            resolution.rejected_symbols.get(&global_index).and_then(|s| s.original).unwrap_or(def)
        } else {
            def
        };
        Some((global_index.index(), def))
    }
}

impl<'a, 'link> GcGraphView<'a, 'link> {
    fn new(pre: &'a GcPre<'link>, targets: &'a [&'link [GcTarget]], rings: &'a [Vec<u32>], files: &[FileRef]) -> Self {
        assert_eq!(pre.per_file.len(), files.len());
        assert_eq!(targets.len(), files.len());
        for (graph, file) in pre.per_file.iter().zip(files) {
            assert_eq!(graph.section_count(), file.sections.len());
        }
        Self { files: &pre.per_file, targets, rings, lazy: None }
    }

    fn walking(self, lazy: Option<Walk<'a>>) -> Self {
        Self { lazy, ..self }
    }

    #[inline]
    fn section(self, section: InputSectionId) -> (&'link [GcEdge], &'link [GcTarget]) {
        let file = section.file().index();
        let input = section.section().index();
        // SAFETY: `new` coupled every graph to the corresponding parsed file,
        // and all worklist nodes enter through `Live`, whose capability checks
        // the same file/section universe. `GcFileEdges` validated monotone,
        // in-range offsets at construction or cache decode.
        unsafe {
            let graph = *self.files.get_unchecked(file);
            let offsets = graph.offsets();
            let lo = *offsets.get_unchecked(input) as usize;
            let hi = *offsets.get_unchecked(input + 1) as usize;
            (graph.edges().get_unchecked(lo..hi), *self.targets.get_unchecked(file))
        }
    }

    /// Prefetch the edge-list bounds `section` reads.
    #[inline]
    fn prefetch_offsets(self, section: InputSectionId) {
        if let Some(graph) = self.files.get(section.file().index())
            && let Some(offset) = graph.offsets().get(section.section().index() + 1)
        {
            prefetch_read(offset);
        }
    }

    /// Prefetch the first edge of `section`.
    #[inline]
    fn prefetch_edges(self, section: InputSectionId) {
        let file = section.file().index();
        let Some(graph) = self.files.get(file) else {
            return;
        };
        let input = section.section().index();
        let (Some(&lo), Some(&hi)) = (graph.offsets().get(input), graph.offsets().get(input + 1)) else {
            return;
        };
        if let Some(edge) = graph.edges().get(lo as usize..hi as usize).and_then(|edges| edges.first()) {
            prefetch_read(edge);
        }
    }
}

/// Each global's GC target, filled the first time any file's referenced-symbol
/// bitmap reaches it: most referenced globals (libc, runtime and common
/// helpers) are named by many files, and a hit skips the definition and the
/// defining symbol's section index, two dependent misses. Words: 0 unknown,
/// `NO_TARGET` for a global with no input section, else the `GcTarget`.
struct TargetCache<'link>(&'link [AtomicU64]);

const NO_TARGET: u64 = u64::MAX;

const _: () = assert!(
    std::mem::size_of::<u64>() == std::mem::size_of::<AtomicU64>()
        && std::mem::align_of::<u64>() == std::mem::align_of::<AtomicU64>()
);

impl<'link> TargetCache<'link> {
    fn new(storage: &'link LinkStorage, len: usize) -> Self {
        // Arena slices are virgin zeroed pages, never recycled heap blocks
        // that would first be cleared serially: only referenced globals'
        // words are touched.
        let words = storage.with_arena(|arena| arena.slice_zeroed::<u64>(len));
        // Lookups read a slot before they write it. A first read of a virgin
        // page maps the shared zero page, and the write after it copies the
        // page and flushes every worker's TLB, while workers contend for the
        // page-table lock. Fault a large table in for writing first, one
        // span per worker.
        if len >= 1 << 16 {
            words.par_chunks_mut(1 << 15).for_each(|span| {
                for word in span.iter_mut().step_by(4096 / std::mem::size_of::<u64>()) {
                    // SAFETY: `word` is a valid, exclusive reference.
                    unsafe { std::ptr::write_volatile(word, 0) };
                }
            });
        }
        // SAFETY: AtomicU64 has u64's size, alignment and bit validity
        // (checked above), and the words are reached only through this view.
        Self(unsafe { &*(std::ptr::from_mut(words) as *const [AtomicU64]) })
    }

    #[inline]
    fn get(&self, key: usize, resolve: impl FnOnce() -> Option<InputSectionId>) -> GcTarget {
        let Some(slot) = self.0.get(key) else {
            return resolve().map_or(GcTarget(0), GcTarget::resolved);
        };
        match slot.load(Ordering::Relaxed) {
            0 => {
                let target = resolve().map_or(GcTarget(0), GcTarget::resolved);
                slot.store(if target.0 == 0 { NO_TARGET } else { target.0 }, Ordering::Relaxed);
                target
            }
            NO_TARGET => GcTarget(0),
            word => GcTarget(word),
        }
    }
}

/// Where a referenced global's definition is read from: its record (read only
/// on a target-cache miss, and prefetched before), or a definition known
/// already.
#[derive(Clone, Copy)]
enum DefSource<'d> {
    Global(bald_global_table::GlobalRef<'d, 'd>),
    Known(Definition),
}

impl DefSource<'_> {
    #[inline]
    fn def(self) -> Definition {
        match self {
            DefSource::Global(global) => global.def(),
            DefSource::Known(def) => def,
        }
    }
}

/// `key_of` names a referenced global symbol's cache slot and its definition
/// (not read on a cache hit); `None` leaves the symbol without a target.
/// `recorded[key]`, when present and nonzero, is a section definition's
/// section index + 1 (`ResolveMid::def_sections`): its symbol is not read.
fn prepare_gc<'link, 'd, F>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    pre: GcPre<'link>,
    keys: usize,
    (lld, replacing, relocatable, record): (bool, bool, bool, bool),
    (key_of, recorded): (F, &[u32]),
    (discarded, prefilled): (&[Option<Vec<bool>>], Vec<&'link mut [u64]>),
) -> GcEarly<'link>
where
    F: Fn(FileId, SymbolId) -> Option<(usize, DefSource<'d>)> + Sync,
{
    let live = Live::recording(files, record);
    let mut worklist = Vec::new();
    let cache = TargetCache::new(storage, keys);
    // DENSE packed table (one slot per referenced global, in bit order —
    // matching the dense indices the edge words carry). A couple of MB total,
    // so the drain's random lookups stay cache-resident.
    let mut prefilled: Vec<Option<&'link mut [u64]>> = prefilled.into_iter().map(Some).collect();
    prefilled.resize_with(files.len(), || None);
    let targets: Vec<&'link [GcTarget]> = files
        .par_iter()
        .zip(prefilled)
        .enumerate()
        .map(|(fi, (obj, prefilled))| {
            let nref = *pre.rank[fi].last().unwrap_or(&0) as usize;
            // SAFETY: nref counts set bits in this object's symbol bitmap, so
            // it cannot exceed the validated Sym table; GcTarget is smaller.
            let t: &'link mut [GcTarget] = storage.with_arena(|arena| {
                // SAFETY: `nref` is derived from the already validated edge
                // table for this object.
                unsafe { arena.slice_zeroed_trusted_len(nref) }
            });
            let referenced = || {
                pre.referenced[fi].iter().enumerate().flat_map(|(w, &bits)| {
                    std::iter::successors(Some(bits).filter(|&b| b != 0), |&b| Some(b & (b - 1)).filter(|&b| b != 0))
                        .map(move |b| w * 64 + b.trailing_zeros() as usize)
                })
            };
            // Each referenced symbol's key is found `AHEAD` symbols early,
            // prefetching its cache slot and definition, and waits in a ring.
            const AHEAD: usize = 8;
            let lookup = |i: usize| {
                let (key, def) = (i < obj.symbols.len())
                    .then(|| key_of(FileId::from_usize_unchecked(fi), SymbolId::from_usize_unchecked(i)))
                    .flatten()?;
                if let Some(slot) = cache.0.get(key) {
                    prefetch_read(slot);
                }
                if let DefSource::Global(global) = def {
                    prefetch_read(global.def_for_prefetch());
                }
                Some((key, def))
            };
            let resolve = |key: usize, def: DefSource<'d>| {
                cache.get(key, || {
                    let def = def.def();
                    match (recorded.get(key), def) {
                        (Some(&section), Definition::Section(r)) if section != 0 => {
                            Some(InputSectionId::new(r.file, SectionId::from_u32(section - 1)))
                        }
                        _ => definition_section(files, def),
                    }
                })
            };
            // Resolution filled the plain names' targets; the rest
            // (`u64::MAX`) are found here.
            if let Some(table) = prefilled.filter(|table| table.len() == nref) {
                let t: &'link mut [GcTarget] = bytemuck::cast_slice_mut(table);
                for (di, i) in referenced().enumerate() {
                    if t[di].0 == u64::MAX {
                        t[di] = lookup(i).map_or(GcTarget(0), |(key, def)| resolve(key, def));
                    }
                }
                return &*t;
            }
            let mut ahead = referenced();
            let mut ring = [None; AHEAD];
            for slot in &mut ring {
                *slot = ahead.next().and_then(lookup);
            }
            let mut di = 0usize;
            for _ in referenced() {
                let next = ahead.next().and_then(lookup);
                if let Some((key, def)) = std::mem::replace(&mut ring[di % AHEAD], next) {
                    t[di] = resolve(key, def);
                }
                di += 1;
            }
            debug_assert_eq!(di, nref);
            &*t
        })
        .collect();
    // A CIE's personality lives only through a live FDE, as in GNU ld;
    // LLD rooted every CIE's personality (LLD #165097).
    if !lld {
        bald_gc_state::gnu_frame_roots(&pre, files, &live, &mut worklist, |file, index| {
            targets[file].get(index).and_then(|target| target.section())
        });
    }
    let rings = files.par_iter().map(|obj| group_ring(obj)).collect();
    for &section in &pre.pinned {
        if discarded[section.file().index()].as_ref().is_some_and(|mask| mask[section.section().index()]) {
            continue;
        }
        let object = &files[section.file().index()];
        let header = &object.sections[section.section().index()];
        if !relocatable && header.sh_flags & bald_elf_types::SHF_EXCLUDE != 0
            || lld
                && !object.sec_class[section.section().index()].alloc()
                && !bald_section_class::lld_non_alloc_root(object.section_name(header), header)
        {
            continue;
        }
        let mut partial_header;
        let header = if relocatable && header.sh_flags & bald_elf_types::SHF_EXCLUDE != 0 {
            partial_header = *header;
            partial_header.sh_flags &= !bald_elf_types::SHF_EXCLUDE;
            &partial_header
        } else {
            header
        };
        // Constructor arrays are intrinsic roots of partial links, even
        // when a GNU script replaces the default KEEP statements.
        let partial_array = relocatable
            && matches!(
                header.sh_type,
                bald_elf_types::SHT_INIT_ARRAY | bald_elf_types::SHT_FINI_ARRAY | bald_elf_types::SHT_PREINIT_ARRAY
            );
        let name = object.section_name(header);
        if relocatable
            && !lld
            && header.sh_flags & bald_section_class::SHF_GNU_RETAIN == 0
            && [b".ctors".as_slice(), b".dtors"]
                .iter()
                .any(|prefix| name == *prefix || name.starts_with(prefix) && name.get(prefix.len()) == Some(&b'.'))
        {
            continue;
        }
        if !partial_array && !bald_section_class::keeps_pin(name, header, lld, replacing) {
            continue;
        }
        if bald_section_class::unlinked_patchable_entries(name, header) {
            warn_unlinked_patchable_entries(object);
        }
        if live.mark_root(section) {
            worklist.push(section);
        }
    }
    GcEarly {
        storage,
        pre,
        live,
        worklist,
        targets,
        rings,
        fdes: ArmedFdes::default(),
        cache,
        def_sections: Vec::new(),
        failure: TableFailure::default(),
    }
}

#[cold]
#[inline(never)]
fn warn_unlinked_patchable_entries(object: &FileRef<'_>) {
    eprintln!(
        "bald: warning: {}: __patchable_function_entries has no SHF_LINK_ORDER link to its \
         functions, so --gc-sections keeps all of it (rebuild with a newer compiler)",
        object.name
    );
}

/// Stage 1 of the staged gc, between resolve's phase 2 and its merge:
/// build the packed symbol->section target table from the phase-2 view
/// (object-file section definitions are final there), then mark the entry.
/// Callers must gate on no options that can alter definitions during
/// `resolve_finish`; those links initialize the same engine from the final
/// resolution in [`collect_after_resolve`]. `__start_/__stop_` roots and an
/// entry re-check are applied in `gc_finish`; marking is monotone, so late
/// roots reach the same fixpoint as early ones.
pub fn gc_early<'link>(
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    (mid, def_sections, gc_targets): (&bald_resolve_shards::ResolveMid<'link>, Vec<u32>, Vec<&'link mut [u64]>),
    pre: GcPre<'link>,
    entry: &[u8],
    policy: (bool, bool, bool, bool),
    discarded: &[Option<Vec<bool>>],
) -> GcEarly<'link> {
    let keys = mid.globals.len();
    let mut early = prepare_gc(
        storage,
        files,
        pre,
        keys,
        policy,
        (
            |file, symbol| {
                let obj = &files[file.index()];
                let local = symbol.index().checked_sub(obj.first_global)?;
                Some((mid.def_slot(file.index(), local), DefSource::Global(mid.peek_global(file.index(), local))))
            },
            &def_sections,
        ),
        (discarded, gc_targets),
    );
    early.def_sections = def_sections;
    if let Some(Definition::Section(r)) = mid.lookup_def(entry)
        && let Some(x) = files[r.file.index()].sym_real_section(r.sym.index())
        && early.live.mark_root(InputSectionId::new(r.file, x))
    {
        early.worklist.push(InputSectionId::new(r.file, x));
    }
    early
}

/// Expand one section's compact precomputed edge list, marking targets.
#[inline]
fn expand_pre(graph: GcGraphView<'_, '_>, live: &Live, section: InputSectionId, out: &mut Vec<InputSectionId>) {
    let file = section.file();
    let (edges, file_targets) = graph.section(section);
    for &edge in edges {
        let t = match edge.target() {
            GcEdgeTarget::Global(index) => {
                let Some(section) = file_targets.get(index).and_then(|target| target.section()) else {
                    continue;
                };
                section
            }
            // Direct edges are section indices in the file being walked.
            GcEdgeTarget::Local(section) => InputSectionId::new(file, section),
        };
        if live.mark_from(t, section) {
            out.push(t);
        }
    }
    if let Some(walk) = graph.lazy {
        walk(section, &mut |t| {
            if live.mark_from(t, section) {
                out.push(t);
            }
        });
    }
    if let Some(&next) = graph.rings.get(file.index()).and_then(|r| r.get(section.section().index()))
        && next != u32::MAX
    {
        let t = InputSectionId::new(file, SectionId::from_u32(next));
        if live.mark_from(t, section) {
            out.push(t);
        }
    }
}

/// Drain a worklist to its fixpoint over the compact edges.
fn drain_pre(graph: GcGraphView<'_, '_>, live: &Live, worklist: &mut Vec<InputSectionId>) {
    // Work-stealing traversal, no global rounds: level-synchronous rounds
    // are bound by their barriers and by edge-chasing latency, not by core
    // count. Each task expands a batch and spawns its successors, so a worker
    // that finds new nodes keeps going instead of waiting for a round.
    // `live.mark` is an atomic test-and-set and `expand_pre` pushes only what
    // it newly marked, so no node is ever expanded twice and the scope ends
    // exactly at the fixpoint. The live set is a reachability closure, so
    // traversal order cannot change it.
    const BATCH: usize = 64;
    if worklist.is_empty() {
        return;
    }
    fn go<'sc, 'link: 'sc>(
        sc: &rayon::Scope<'sc>,
        graph: GcGraphView<'sc, 'link>,
        live: &'sc Live,
        mut batch: Vec<InputSectionId>,
    ) {
        let mut found = Vec::new();
        loop {
            found.clear();
            // Prefetch each section's edge bounds before its first edge.
            for (index, &section) in batch.iter().enumerate() {
                if let Some(&ahead) = batch.get(index + 8) {
                    graph.prefetch_offsets(ahead);
                }
                if let Some(&ahead) = batch.get(index + 4) {
                    graph.prefetch_edges(ahead);
                }
                expand_pre(graph, live, section, &mut found);
            }
            if found.is_empty() {
                return;
            }
            // Hand off all but one batch; carry on with the rest on this
            // worker, which keeps a deep narrow chase spawn-free.
            while found.len() > BATCH {
                let tail = found.split_off(found.len() - BATCH);
                sc.spawn(move |sc| go(sc, graph, live, tail));
            }
            std::mem::swap(&mut batch, &mut found);
        }
    }
    let seed = std::mem::take(worklist);
    rayon::scope(|sc| {
        for chunk in seed.chunks(BATCH) {
            let batch = chunk.to_vec();
            sc.spawn(move |sc| go(sc, graph, live, batch));
        }
    });
}

/// Apply the conditional FDE edges (live function -> its LSDA chain) and
/// re-drain until nothing changes.
fn fde_fixpoint(graph: GcGraphView<'_, '_>, live: &Live, fdes: &ArmedFdes, worklist: &mut Vec<InputSectionId>) {
    loop {
        // Atomic marking makes the closure independent of scan order.
        let mut activated = false;
        let found: Vec<InputSectionId> = if let [group] = fdes.groups.as_slice() {
            let (found, changed) = expand_live_dependents(
                group,
                |func| live.get(func),
                |source, target| live.mark_from(target, source),
                |target, out| expand_pre(graph, live, target, out),
            );
            activated = changed;
            found
        } else {
            fdes.groups
                .par_iter()
                .flat_map_iter(|group| {
                    let marked = |&(source, target): &(InputSectionId, InputSectionId)| live.mark_from(target, source);
                    live_dependents(group, |func| live.get(func)).filter(marked).map(|(_, target)| target)
                })
                .collect()
        };
        if found.is_empty() && !activated {
            break;
        }
        worklist.extend(found);
        drain_pre(graph, live, worklist);
    }
}

/// Run the FDE fixpoint on GC-owned targets, concurrently with resolution finish.
pub fn gc_drain(early: &mut GcEarly<'_>, files: &[FileRef<'_>]) {
    let GcEarly { pre, live, worklist, targets, rings, fdes, .. } = early;
    let pre: &GcPre = pre;
    let graph = GcGraphView::new(pre, targets, rings, files);
    let (armed, ()) = rayon::join(|| arm(pre, targets, files), || drain_pre(graph, live, worklist));
    *fdes = armed;
    fde_fixpoint(graph, live, fdes, worklist);
}

fn arm(pre: &GcPre<'_>, targets: &[&[GcTarget]], files: &[FileRef<'_>]) -> ArmedFdes {
    let tof = |file: FileId, symbol: SymbolId| -> Option<InputSectionId> {
        let obj = &files[file.index()];
        let i = symbol.index();
        obj.symbols.get(i)?;
        if i < obj.first_global {
            return obj.sym_real_section(i).map(|section| InputSectionId::new(file, section));
        }
        // FDE skeletons carry RAW symbol indices; the table is
        // dense, so translate through the referenced-bit rank.
        let f = file.index();
        let di = dense_idx(pre.referenced[f], pre.rank[f], i) as usize;
        targets[f].get(di).and_then(|target| target.section())
    };
    let mut armed = arm_fdes(pre, files, &tof);
    append_link_order_edges(files, &mut armed.groups);
    armed
}
/// Inputs used to apply final-resolution roots and sweep the compact mark.
pub struct GcInputs<'a, 'link> {
    pub lld: bool,
    pub relocatable: bool,
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub discarded: &'a mut [Option<Vec<bool>>],
    pub entry: &'a [u8],
    pub undefined: &'a [bald_script_name::Name],
    /// Symbols the output names through DT_INIT/DT_FINI, including ELFv1 descriptors.
    pub header_roots: &'a [&'a str],
    pub keep_exported: bool,
    /// The globals named by what input shared libraries reference or
    /// define. Without `keep_exported`, their regular definitions are the
    /// exports an executable must keep (`malloc` that libc calls back into).
    pub dynamic_globals: &'a [Option<GlobalId>],
    pub version_script: Option<&'a bald_version_script::VersionScript>,
    /// `--dynamic-list`/`--export-dynamic-symbol`: roots without `keep_exported`.
    pub dynamic_list: Option<&'a bald_version_script::DynamicList>,
    /// GNU `-z start-stop-gc` suppresses each marker's first GC visit.
    pub start_stop_gc: bool,
    pub script: Option<&'a bald_script_sections::Sections>,
}

/// Run the compact GC engine after symbol resolution for links whose options
/// can change definitions during `resolve_finish` (`--defsym`, aliases, and
/// `--just-symbols`). Ordinary links use [`gc_early`] to overlap the same
/// engine's mark with the resolution tail.
/// `def_sections`: the walk's note of each global's section definition's
/// section + 1 (`ResolveMid::def_sections`), or empty.
pub fn collect_after_resolve<'link>(
    storage: &'link LinkStorage,
    pre: GcPre<'link>,
    inputs: GcInputs<'_, 'link>,
    (lld, record): (bool, bool),
    def_sections: Vec<u32>,
) -> anyhow::Result<(Option<Box<GcParents>>, Vec<u64>)> {
    if lld && !inputs.resolution.rejected_symbols.is_empty() {
        collect_resolved::<true>(storage, pre, inputs, (lld, record), def_sections)
    } else {
        collect_resolved::<false>(storage, pre, inputs, (lld, record), def_sections)
    }
}

fn collect_resolved<'link, const CONDITIONAL: bool>(
    storage: &'link LinkStorage,
    pre: GcPre<'link>,
    inputs: GcInputs<'_, 'link>,
    (lld, record): (bool, bool),
    def_sections: Vec<u32>,
) -> anyhow::Result<(Option<Box<GcParents>>, Vec<u64>)> {
    let files = inputs.files;
    let resolution = inputs.resolution;
    let keys = resolution.globals.len();
    let replacing = inputs.script.is_some_and(|script| script.insert().is_none() && !script.default_precedes);
    let mut early = prepare_gc(
        storage,
        files,
        pre,
        keys,
        (lld, replacing, inputs.relocatable, record),
        (
            |file, symbol| {
                let obj = &files[file.index()];
                let global = symbol.index().checked_sub(obj.first_global)?;
                let global_index = *resolution.file_globals.get(file.index())?.get(global)?;
                let global = resolution.globals.get(global_index.index())?;
                let def = if CONDITIONAL && matches!(global.def(), Definition::LinkerDefined) {
                    DefSource::Known(
                        resolution.rejected_symbols.get(&global_index).and_then(|s| s.original).unwrap_or(global.def()),
                    )
                } else {
                    DefSource::Global(global)
                };
                Some((global_index.index(), def))
            },
            &def_sections,
        ),
        (inputs.discarded, Vec::new()),
    );
    early.def_sections = def_sections;
    if early.pre.lazy {
        let key_of = resolution_key(files, resolution, CONDITIONAL);
        let GcEarly { pre, live, worklist, targets, rings, fdes, cache, def_sections, failure, .. } = &mut early;
        let pre: &GcPre = pre;
        let walk = lazy_targets(files, &key_of, cache, (def_sections, failure));
        let graph = GcGraphView::new(pre, targets, rings, files).walking(Some(&walk));
        let (armed, ()) = rayon::join(|| arm(pre, targets, files), || drain_pre(graph, live, worklist));
        *fdes = armed;
        fde_fixpoint(graph, live, fdes, worklist);
    } else {
        gc_drain(&mut early, files);
    }
    gc_finish(early, inputs)
}

/// Stage 3 of the staged gc, after `resolve_finish`: apply the roots only
/// the final resolution can name (`__start_/__stop_` encapsulation targets,
/// an entry defined via alias), re-drain — monotone marking makes the late
/// application converge to the same fixpoint — and sweep dead sections
/// into the discard masks. Returns the mark's parents (when recorded) and
/// the swept globals' bits (see `dead_globals`).
pub fn gc_finish<'link>(early: GcEarly<'link>, inputs: GcInputs<'_, 'link>) -> anyhow::Result<(Option<Box<GcParents>>, Vec<u64>)> {
    let GcInputs {
        lld,
        relocatable,
        files,
        resolution,
        discarded,
        entry,
        undefined,
        header_roots,
        keep_exported,
        dynamic_globals,
        version_script,
        dynamic_list,
        start_stop_gc,
        script,
    } = inputs;
    // `__start_`/`__stop_` markers keep the sections they select through
    // the references a live section makes (ld's `-z nostart-stop-gc`), or,
    // where they are exported, outright, as GNU ld keeps an export's section.
    // Disabling implicit marker edges does not disable explicit -u roots.
    // A partial link leaves automatic start/stop markers undefined; their
    // references cannot retain identifier sections until the final link.
    let start_stop = (!relocatable
        && (!start_stop_gc || !undefined.is_empty() || !resolution.start_stop_defined.is_empty()))
    .then(|| StartStop::with_policy(files, resolution, if lld { None } else { script }, !lld && !start_stop_gc));
    let start_stop = start_stop
        .map(|mut markers| {
            if lld && start_stop_gc {
                markers.libc_only();
            }
            markers
        })
        .filter(|markers| !markers.is_empty());
    let mut late_roots: Vec<InputSectionId> = if keep_exported {
        exported_section_roots(files, resolution, version_script)
    } else {
        let mut roots = dynamic_reference_roots(files, resolution, dynamic_globals);
        if let Some(list) = dynamic_list {
            roots.extend(dynamic_list_roots(files, resolution, list, lld));
        }
        roots
    };
    if let Some(sc) = script {
        late_roots.extend(script_keep_roots(files, sc));
    }
    let mut start_stop_edges = None;
    if let Some(markers) = &start_stop
        && (!start_stop_gc || lld)
        && !if keep_exported {
            !lld && markers.root_exports(resolution, version_script, &mut late_roots)
        } else {
            markers.root_dynamic(dynamic_globals, &mut late_roots)
        }
    {
        let mut group = ArmedFdeGroup { fdes: Vec::new(), lsdas: Vec::new() };
        let mut starts = Vec::with_capacity(markers.targets.len());
        for targets in &markers.targets {
            starts.push(group.lsdas.len() as u32);
            group.lsdas.extend(targets);
        }
        let referrers = if early.pre.lazy {
            markers.referrers_lazy(files, resolution)
        } else {
            markers.referrers(files, resolution, &early.pre)
        };
        for (func, name) in referrers {
            let name = name as usize;
            group.fdes.push(Fde { func, lsda_start: starts[name], lsda_len: markers.targets[name].len() as u32 });
        }
        start_stop_edges = Some(group);
    }
    // The entry may have been defined by the finish tail (e.g. a --defsym
    // alias copying a section definition) — cheap to re-check.
    // -u/--undefined/--require-defined is both an archive-extraction request
    // and a GC root. Extraction happens before this phase; retain the selected
    // definition and everything reachable from it just like the entry point.
    for name in std::iter::once(entry)
        .chain(undefined.iter().map(|name| name.as_bytes()))
        .chain(header_roots.iter().map(|name| name.as_bytes()))
    {
        if let Some(g) = resolution.lookup(name)
            && let Definition::Section(r) = g.def()
            && let Some(x) = files[r.file.index()].sym_real_section(r.sym.index())
        {
            late_roots.push(InputSectionId::new(r.file, x));
        }
        // A marker named so (`--defsym a=__start_foo`) keeps its sections.
        if let Some(markers) = &start_stop
            && let Some(at) = resolution.lookup_idx(name).and_then(|g| markers.marker(g))
        {
            late_roots.extend(&markers.targets[at as usize]);
        }
    }
    let GcEarly { storage, pre, live, mut worklist, mut targets, rings, mut fdes, cache, def_sections, failure } = early;
    // With a lazy precompute, reached sections' relocations are read
    // through the final resolution.
    let key_of = resolution_key(files, resolution, lld && !resolution.rejected_symbols.is_empty());
    let walk = lazy_targets(files, &key_of, &cache, (&def_sections, &failure));
    let lazy: Option<Walk<'_>> = pre.lazy.then_some(&walk);
    let alias_edges = bald_script_gc_roots::edges(script, resolution, files);
    for name in std::iter::once(entry)
        .chain(undefined.iter().map(|name| name.as_bytes()))
        .chain(header_roots.iter().map(|name| name.as_bytes()))
    {
        if let Some(&target) = alias_edges.get(name) {
            late_roots.push(target);
        }
    }
    let mut changed = false;
    if !alias_edges.is_empty() {
        for (fi, file) in files.iter().enumerate() {
            let mut rewritten = None;
            for (word, &bits) in pre.referenced[fi].iter().enumerate() {
                let mut bits = bits;
                while bits != 0 {
                    let symbol = word * 64 + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    if let Some(&target) = alias_edges.get(file.sym_name(&file.symbols[symbol])) {
                        let table = rewritten.get_or_insert_with(|| targets[fi].to_vec());
                        let index = dense_idx(pre.referenced[fi], pre.rank[fi], symbol) as usize;
                        table[index] = GcTarget::resolved(target);
                    }
                }
            }
            if let Some(table) = rewritten {
                targets[fi] = storage.with_arena(|arena| &*arena.copy_slice(&table));
                for si in 0..file.sections.len() {
                    let section = InputSectionId::from_usize_unchecked(fi, si);
                    if live.get(section) {
                        worklist.push(section);
                        changed = true;
                    }
                }
            }
        }
    }
    if let Some(group) = start_stop_edges.filter(|group| !group.fdes.is_empty()) {
        fdes.groups.push(group);
        changed = true;
    }
    for section in late_roots {
        if live.mark_root(section) {
            worklist.push(section);
            changed = true;
        }
    }
    if changed {
        let graph = GcGraphView::new(&pre, &targets, &rings, files).walking(lazy);
        drain_pre(graph, &live, &mut worklist);
        fde_fixpoint(graph, &live, &fdes, &mut worklist);
    }
    loop {
        if !lld {
            let roots = bald_gc_state::kept_metadata_targets(&live, files, resolution, discarded);
            worklist.extend(roots.into_iter().filter(|&s| live.mark(s)));
        }
        if worklist.is_empty() {
            break;
        }
        let graph = GcGraphView::new(&pre, &targets, &rings, files).walking(lazy);
        drain_pre(graph, &live, &mut worklist);
        fde_fixpoint(graph, &live, &fdes, &mut worklist);
    }
    if !lld {
        bald_gc_state::sweep_metadata(&pre, &live, files, resolution, discarded);
    }
    let (collectable, swept) = sweep_pre(&pre, &live, files, discarded);
    // The bits pay for their pass only where most sections died and most
    // globals are referenced (only a referenced global's section is known).
    let referenced: usize = pre.rank.iter().map(|rank| rank.last().map_or(0, |&count| count as usize)).sum();
    let dead = if swept * 2 >= collectable && !def_sections.is_empty() && def_sections.len() <= resolution.globals.len()
    {
        recorded_dead_globals(resolution, &def_sections, &pre, &live)
    } else if swept * 2 >= collectable && referenced * 2 >= cache.0.len() {
        dead_globals(&cache, &pre, &live)
    } else {
        Vec::new()
    };
    if !lld && script.is_some_and(|s| s.insert().is_none() && !s.default_precedes) {
        bald_gc_state::script_frames::sweep(&live, files, discarded);
    }
    bald_gc_state::sweep_link_order(files, discarded);
    drop(walk);
    if let Some((_, error)) = failure.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner) {
        return Err(error);
    }
    Ok((live.into_parents().map(Box::new), dead))
}

/// `dead_globals` for every global, from the walk's note of each section
/// definition's section (`def_sections`), not only referenced ones.
fn recorded_dead_globals(resolution: &Resolution<'_>, sections: &[u32], pre: &GcPre<'_>, live: &Live) -> Vec<u64> {
    let mut dead = vec![0u64; sections.len().div_ceil(64)];
    dead.par_iter_mut().enumerate().for_each(|(word, bits)| {
        let at = word * 64..((word + 1) * 64).min(sections.len());
        for (offset, (&section, global)) in sections[at.clone()].iter().zip(at.map(|g| resolution.globals.at(g))).enumerate() {
            let (Some(index), Definition::Section(r)) = (section.checked_sub(1), global.def()) else { continue };
            let index = index as usize;
            let collectable =
                pre.collectable[r.file.index()].get(index / 64).is_some_and(|word| word & (1 << (index % 64)) != 0);
            if collectable && !live.get(InputSectionId::new(r.file, SectionId::from_usize_unchecked(index))) {
                *bits |= 1 << offset;
            }
        }
    });
    dead
}

/// One bit per global whose definition, as a reference resolved it, lies in
/// a section the sweep discards (collectable and unmarked). Only a section
/// definition resolves to a section, so a set bit implies one; its value
/// stays zero and its section is dropped, which layout takes from this bit
/// without reading the global's record, its defining symbol or placement.
fn dead_globals(cache: &TargetCache<'_>, pre: &GcPre<'_>, live: &Live) -> Vec<u64> {
    let mut dead = vec![0u64; cache.0.len().div_ceil(64)];
    dead.par_iter_mut().enumerate().for_each(|(word, bits)| {
        for (offset, slot) in cache.0[word * 64..((word + 1) * 64).min(cache.0.len())].iter().enumerate() {
            let target = slot.load(Ordering::Relaxed);
            if target == 0 || target == NO_TARGET {
                continue;
            }
            let Some(section) = GcTarget(target).section() else {
                continue;
            };
            let index = section.section().index();
            let collectable = pre.collectable[section.file().index()]
                .get(index / 64)
                .is_some_and(|word| word & (1 << (index % 64)) != 0);
            if collectable && !live.get(section) {
                *bits |= 1 << offset;
            }
        }
    });
    dead
}
