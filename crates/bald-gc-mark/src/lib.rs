#![forbid(unsafe_code)]

use bald_gc_closure::targets::{Definitions, TargetCache, file_targets, record_target};
use bald_gc_closure::{GcTarget, MarkGraph, Threads, drain_pre, fde_fixpoint};
use bald_gc_pre::{GcPre, dense_idx};
use bald_gc_section_scan::script_keep_roots;
use bald_gc_start_stop::StartStop;
use bald_gc_start_stop::exports::{dynamic_list_roots, dynamic_reference_roots, exported_section_roots};
use bald_gc_state::{FramePolicy, GroupRing, Live, definition_section, group_ring, sweep_pre, sweeps};
use bald_gc_unwind::chase::Waiting;
use bald_gc_unwind::conditional::Passes;
use bald_gc_unwind::late::{Late, finish_marks};
use bald_gc_unwind::roots::{Named, Roots, gnu_frame_roots, mark_roots, named_roots};
use bald_gc_unwind::{ArmedFdeGroup, ArmedFdes, Marks, append_link_order_edges, arm_fdes, marker_group};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, ObjectFile, SectionId, SymbolId};
use bald_par::ParIteratorExt;
use bald_resolve_types::{Definition, GcParents, Resolution};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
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
    rings: Vec<GroupRing>,
    fdes: ArmedFdes,
    /// Each global's definition section, where a reference resolved it.
    cache: TargetCache<'link>,
    /// The walk's note of each global's section definition's section + 1
    /// (`ResolveMid::def_sections`), or empty.
    def_sections: Vec<u32>,
}

/// Definitions between the phases of resolution, for [`gc_early`].
struct MidDefinitions<'a, 'link> {
    files: &'a [FileRef<'link>],
    mid: &'a bald_resolve_shards::ResolveMid<'link>,
}

impl Definitions for MidDefinitions<'_, '_> {
    #[inline]
    fn slot(&self, file: FileId, symbol: usize) -> Option<usize> {
        let local = symbol.checked_sub(self.files[file.index()].first_global)?;
        Some(self.mid.file_globals[file.index()][local].index())
    }
    #[inline]
    fn definition(&self, slot: usize) -> &Definition {
        &self.mid.globals[slot].def
    }
}

/// Final definitions. `CONDITIONAL` sees through those that a linker script
/// replaced.
struct FinalDefinitions<'a, 'link, const CONDITIONAL: bool> {
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
}

impl<const CONDITIONAL: bool> Definitions for FinalDefinitions<'_, '_, CONDITIONAL> {
    #[inline]
    fn slot(&self, file: FileId, symbol: usize) -> Option<usize> {
        let global = symbol.checked_sub(self.files[file.index()].first_global)?;
        let slot = self.resolution.file_globals.get(file.index())?.get(global)?.index();
        (slot < self.resolution.globals.len()).then_some(slot)
    }
    #[inline]
    fn definition(&self, slot: usize) -> &Definition {
        let def = &self.resolution.globals[slot].def;
        if CONDITIONAL && matches!(def, Definition::LinkerDefined) {
            let id = GlobalId::from_usize_unchecked(slot);
            self.resolution.rejected_symbols.get(&id).and_then(|s| s.original.as_ref()).unwrap_or(def)
        } else {
            def
        }
    }
}

/// A run of reference bits starts partway through the file. The packed
/// targets are local to the run, but definition slots use absolute symbol
/// indices. Ignore any set padding bits in the last word as for a full file.
struct RunDefinitions<'a, D> {
    source: &'a D,
    first: usize,
    symbols: usize,
}

impl<D: Definitions> Definitions for RunDefinitions<'_, D> {
    #[inline]
    fn slot(&self, file: FileId, symbol: usize) -> Option<usize> {
        let index = self.first + symbol;
        if index >= self.symbols {
            return None;
        }
        self.source.slot(file, index)
    }

    #[inline]
    fn definition(&self, slot: usize) -> &Definition {
        self.source.definition(slot)
    }
}

/// `keys` is the number of global slots. [`file_targets`] describes `recorded`.
#[expect(clippy::too_many_arguments, reason = "the link's GC inputs, and the Par its parallel passes start from")]
fn prepare_gc<'link, D: Definitions>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    pre: GcPre<'link>,
    keys: usize,
    (lld, replacing, relocatable, record): (bool, bool, bool, bool),
    (definitions, recorded): (&D, &[u32]),
    discarded: &[Option<Vec<bool>>],
) -> GcEarly<'link> {
    let live = Live::recording(files, record);
    let mut worklist = Vec::new();
    let cache = TargetCache::new(par, storage, keys);
    // DENSE packed table (one slot per referenced global, in bit order —
    // matching the dense indices the edge words carry). A couple of MB total,
    // so the drain's random lookups stay cache-resident.
    let targets: Vec<&'link [GcTarget]> = par
        .iter(files)
        .enumerate()
        .map_par(|par, (fi, obj)| {
            let nref = *pre.rank[fi].last().unwrap_or(&0) as usize;
            let t: &'link mut [GcTarget] = storage.with_arena(|arena| arena.slice_zeroed(nref));
            let file = FileId::from_usize_unchecked(fi);
            let words = pre.referenced[fi];
            const WORDS: usize = 512;
            if nref >= 1 << 16 && rayon::current_num_threads() > 1 {
                // A large file may be the only input. Partition in set-bit
                // order, using actual counts even for cached rank tables.
                let mut rest = &mut *t;
                let jobs: Vec<_> = words
                    .chunks(WORDS)
                    .enumerate()
                    .filter_map(|(i, words)| {
                        let count: usize = words.iter().map(|word| word.count_ones() as usize).sum();
                        let slots = rest.split_off_mut(..count.min(rest.len())).unwrap();
                        (!slots.is_empty()).then_some((i * WORDS * 64, words, slots))
                    })
                    .collect();
                par.into_iter(jobs).for_each(|(first, words, slots)| {
                    let run = RunDefinitions { source: definitions, first, symbols: obj.symbols.len() };
                    file_targets(files, file, words, &run, recorded, &cache, slots);
                });
            } else {
                file_targets(files, file, words, definitions, recorded, &cache, t);
            }
            &*t
        })
        .collect();
    // A CIE's personality lives only through a live FDE, as in GNU ld;
    // LLD rooted every CIE's personality (LLD #165097).
    if !lld {
        let found = gnu_frame_roots(par, &pre, files, record_targets(files, &pre, &targets));
        mark_roots(&found, &mut worklist, &mut FrameRoots(&live));
    }
    let rings = par.iter(files).map(|obj| group_ring(obj)).collect();
    let pins = &mut Pins { files, discarded, live: &live, lld, replacing, relocatable };
    mark_roots(&pre.pinned, &mut worklist, pins);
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
    }
}

/// The functions from `gnu_frame_roots` are kept whatever they are.
struct FrameRoots<'a>(&'a Live);

impl Roots for FrameRoots<'_> {
    fn is_root(&self, _: InputSectionId) -> bool {
        true
    }
    fn mark(&mut self, section: InputSectionId) -> bool {
        self.0.mark(section)
    }
}

/// Which of the sections that the scan notes as pinned are roots of this link.
struct Pins<'a, 'link> {
    files: &'a [FileRef<'link>],
    discarded: &'a [Option<Vec<bool>>],
    live: &'a Live,
    lld: bool,
    replacing: bool,
    relocatable: bool,
}

impl Roots for Pins<'_, '_> {
    fn is_root(&self, section: InputSectionId) -> bool {
        if self.discarded[section.file().index()].as_ref().is_some_and(|mask| mask[section.section().index()]) {
            return false;
        }
        let object = self.files[section.file().index()];
        let index = section.section().index();
        let (name, header) = (object.section_name_at(index), &object.sections[index]);
        // LLD keeps a link-order section only with the section it follows, a startup array too.
        if self.lld && bald_section_class::follows_owner(header) {
            return false;
        }
        let alloc = object.sec_class[index].alloc();
        if !bald_section_class::pin_is_root(name, header, alloc, self.lld, self.replacing, self.relocatable) {
            return false;
        }
        if bald_section_class::unlinked_patchable_entries(name, header) {
            warn_unlinked_patchable_entries(object);
        }
        true
    }

    fn mark(&mut self, section: InputSectionId) -> bool {
        self.live.mark_root(section)
    }
}

#[cold]
#[inline(never)]
fn warn_unlinked_patchable_entries(object: &ObjectFile<'_>) {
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
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn gc_early<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    (mid, def_sections): (&bald_resolve_shards::ResolveMid<'link>, Vec<u32>),
    pre: GcPre<'link>,
    entry: &[u8],
    policy: (bool, bool, bool, bool),
    discarded: &[Option<Vec<bool>>],
) -> GcEarly<'link> {
    let keys = mid.globals.len();
    let mut early =
        prepare_gc(par, storage, files, pre, keys, policy, (&MidDefinitions { files, mid }, &def_sections), discarded);
    early.def_sections = def_sections;
    if let Some(&Definition::Section(r)) = mid.lookup_def(entry)
        && let Some(x) = files[r.file.index()].sym_real_section(r.sym.index())
        && early.live.mark_root(InputSectionId::new(r.file, x))
    {
        early.worklist.push(InputSectionId::new(r.file, x));
    }
    early
}

/// Run the FDE fixpoint on GC-owned targets, concurrently with resolution finish.
pub fn gc_drain(par: &bald_par::Par, early: &mut GcEarly<'_>, files: &[FileRef<'_>]) {
    let GcEarly { pre, live, worklist, targets, rings, fdes, .. } = early;
    let pre: &GcPre = pre;
    let graph = MarkGraph::new(pre, targets, rings, files);
    let (armed, ()) = par.join(|par| arm(par, pre, targets, files), |par| drain_pre(par, graph, live, worklist));
    *fdes = armed;
    fde_fixpoint(par, graph, live, fdes);
}

fn arm(par: &bald_par::Par, pre: &GcPre<'_>, targets: &[&[GcTarget]], files: &[FileRef<'_>]) -> ArmedFdes {
    let mut armed = arm_fdes(par, pre, files, &record_targets(files, pre, targets));
    append_link_order_edges(par, files, &mut armed.groups);
    armed
}

/// Where the symbols of the unwind records lead.
fn record_targets(
    files: &[FileRef<'_>],
    pre: &GcPre<'_>,
    targets: &[&[GcTarget]],
) -> impl Fn(FileId, SymbolId) -> Option<InputSectionId> {
    |file, symbol| {
        let f = file.index();
        record_target(files[f], file, (pre.referenced[f], pre.rank[f]), targets[f], symbol)
    }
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

/// A failed sweep identifies the live SHF_LINK_ORDER record whose owner was collected.
type MarkResult = Result<(Option<Box<GcParents>>, Vec<u64>), InputSectionId>;

/// Run the compact GC engine after symbol resolution for links whose options
/// can change definitions during `resolve_finish` (`--defsym`, aliases, and
/// `--just-symbols`). Ordinary links use [`gc_early`] to overlap the same
/// engine's mark with the resolution tail.
pub fn collect_after_resolve<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    pre: GcPre<'link>,
    inputs: GcInputs<'_, 'link>,
    (lld, record): (bool, bool),
) -> MarkResult {
    if lld && !inputs.resolution.rejected_symbols.is_empty() {
        collect_resolved::<true>(par, storage, pre, inputs, (lld, record))
    } else {
        collect_resolved::<false>(par, storage, pre, inputs, (lld, record))
    }
}

fn collect_resolved<'link, const CONDITIONAL: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    pre: GcPre<'link>,
    inputs: GcInputs<'_, 'link>,
    (lld, record): (bool, bool),
) -> MarkResult {
    let files = inputs.files;
    let resolution = inputs.resolution;
    let keys = resolution.globals.len();
    let replacing = inputs.script.is_some_and(|script| script.insert().is_none() && !script.default_precedes);
    let mut early = prepare_gc(
        par,
        storage,
        files,
        pre,
        keys,
        (lld, replacing, inputs.relocatable, record),
        (&FinalDefinitions::<CONDITIONAL> { files, resolution }, &[]),
        inputs.discarded,
    );
    // Root the entry as `gc_early` does: it reaches most of the image, and
    // left to `gc_finish`'s late roots it was a second drain from one
    // section (ruff: 0.6 ms more). `gc_finish` checks it again.
    if let Some(g) = resolution.lookup(inputs.entry)
        && let Definition::Section(r) = g.def
        && let Some(x) = files[r.file.index()].sym_real_section(r.sym.index())
        && early.live.mark_root(InputSectionId::new(r.file, x))
    {
        early.worklist.push(InputSectionId::new(r.file, x));
    }
    gc_drain(par, &mut early, files);
    gc_finish(par, early, inputs)
}

/// Stage 3 of the staged gc, after `resolve_finish`: apply the roots only
/// the final resolution can name (`__start_/__stop_` encapsulation targets,
/// an entry defined via alias), re-drain — monotone marking makes the late
/// application converge to the same fixpoint — and sweep dead sections
/// into the discard masks. Returns the mark's parents (when recorded) and
/// the swept globals' bits (see `dead_globals`).
pub fn gc_finish<'link>(par: &bald_par::Par, early: GcEarly<'link>, inputs: GcInputs<'_, 'link>) -> MarkResult {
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
    .then(|| StartStop::with_policy(par, files, resolution, if lld { None } else { script }, !lld && !start_stop_gc));
    let start_stop = start_stop
        .map(|mut markers| {
            if lld && start_stop_gc {
                markers.libc_only();
            }
            markers
        })
        .filter(|markers| !markers.is_empty());
    let mut late_roots: Vec<InputSectionId> = if keep_exported {
        exported_section_roots(par, files, resolution, version_script)
    } else {
        let mut roots = dynamic_reference_roots(par, files, resolution, dynamic_globals);
        if let Some(list) = dynamic_list {
            roots.extend(dynamic_list_roots(par, files, resolution, list, lld));
        }
        roots
    };
    if let Some(sc) = script {
        late_roots.extend(script_keep_roots(par, files, sc));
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
        start_stop_edges = Some(marker_group(&markers.targets, &markers.referrers(par, files, resolution, &early.pre)));
    }
    // The entry may have been defined by the finish tail (e.g. a --defsym
    // alias copying a section definition) — cheap to re-check.
    // -u/--undefined/--require-defined is both an archive-extraction request
    // and a GC root. Extraction happens before this phase; retain the selected
    // definition and everything reachable from it just like the entry point.
    let names: Vec<&[u8]> = std::iter::once(entry)
        .chain(undefined.iter().map(|name| name.as_bytes()))
        .chain(header_roots.iter().map(|name| name.as_bytes()))
        .collect();
    named_roots(&names, &NamedSections { files, resolution, markers: start_stop.as_ref() }, &mut late_roots);
    let GcEarly { storage, pre, live, mut worklist, mut targets, rings, mut fdes, cache, def_sections } = early;
    let alias_edges = bald_script_gc_roots::edges(script, resolution, files);
    for name in names {
        if let Some(&target) = alias_edges.get(name) {
            late_roots.push(target);
        }
    }
    // An exported alias keeps its target, as GNU ld keeps an export's section.
    for (name, &target) in &alias_edges {
        let Some(id) = resolution.lookup_idx(name) else { continue };
        let global = &resolution.globals[id.index()];
        if if keep_exported {
            matches!(global.visibility(), 0 | 3)
                && version_script.is_none_or(|v| v.classify_global::<true>(&resolution.globals, id.index()).is_some())
        } else {
            dynamic_globals.contains(&Some(id))
        } {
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
        fdes.start_stop = true;
        changed = true;
    }
    let graph = MarkGraph::new(&pre, &targets, &rings, files);
    let marks =
        LateMarks { threads: Threads::new(par, graph, &live), live: &live, files, resolution, discarded, scans: 0 };
    finish_marks(marks, &late_roots, &fdes.groups, fdes.shared(), worklist, changed, !lld);
    if !lld {
        let policy = if script.is_some_and(|s| s.insert().is_none() && !s.default_precedes) {
            FramePolicy::PruneUnrooted
        } else {
            FramePolicy::Retain
        };
        bald_gc_state::sweep_gnu(par, &pre, &live, files, resolution, discarded, policy);
    }
    let (collectable, swept) = sweep_pre(par, &pre, &live, files, discarded);
    // The bits pay for their pass only where most sections died and most
    // globals are referenced (only a referenced global's section is known).
    let referenced: usize = pre.rank.iter().map(|rank| rank.last().map_or(0, |&count| count as usize)).sum();
    let dead = if swept * 2 >= collectable && !def_sections.is_empty() && def_sections.len() <= resolution.globals.len()
    {
        recorded_dead_globals(par, resolution, &def_sections, &pre, &live)
    } else if swept * 2 >= collectable && referenced * 2 >= cache.len() {
        dead_globals(par, &cache, &pre, &live)
    } else {
        Vec::new()
    };
    let mut lost = bald_gc_state::sweep_link_order(par, files, discarded, &live);
    if let Some(&first) = lost.first() {
        if lld {
            return Err(first);
        }
        if let Some(target) = bald_gc_state::referenced_link_order(files, resolution, discarded, &mut lost) {
            return Err(target);
        }
    }
    Ok((live.into_parents().map(Box::new), dead))
}

/// The names of a link's options after its final resolution.
struct NamedSections<'a, 'link> {
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    markers: Option<&'a StartStop<'link>>,
}

impl Named for NamedSections<'_, '_> {
    fn defined(&self, name: &[u8]) -> Option<InputSectionId> {
        definition_section(self.files, self.resolution.lookup(name)?.def)
    }

    fn selected(&self, name: &[u8]) -> &[InputSectionId] {
        if let Some(markers) = self.markers
            && let Some(at) = self.resolution.lookup_idx(name).and_then(|global| markers.marker(global))
        {
            &markers.targets[at as usize]
        } else {
            &[]
        }
    }
}

/// The marks of [`gc_finish`].
struct LateMarks<'a, 'link> {
    threads: Threads<'a, 'a, 'link>,
    live: &'a Live,
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    discarded: &'a [Option<Vec<bool>>],
    /// How often all metadata was looked through for what it names.
    scans: usize,
}

/// A chain in which metadata and code name each other in turn adds a section
/// with each scan. After this many, such chains are followed to their ends.
const METADATA_SCANS: usize = 3;

impl LateMarks<'_, '_> {
    /// Mark all that the newly marked sections `named` lead to, also through
    /// the metadata `waiting` to be kept, but not through unwind records, and
    /// add it to them.
    #[cold]
    fn chase_metadata(&mut self, mut waiting: FxHashSet<InputSectionId>, named: &mut Vec<InputSectionId>) {
        let mut next = 0;
        while let Some(&section) = named.get(next) {
            next += 1;
            if waiting.remove(&section) {
                let targets =
                    bald_gc_state::metadata_section_targets(section, self.files, self.resolution, self.discarded);
                named.extend(targets.into_iter().filter(|&target| self.live.mark(target)));
            }
            self.threads.expand(section, named);
        }
    }
}

impl Marks for LateMarks<'_, '_> {
    #[inline]
    fn live(&self, section: InputSectionId) -> bool {
        self.threads.live(section)
    }
    #[inline]
    fn mark(&mut self, source: InputSectionId, target: InputSectionId) -> bool {
        self.threads.mark(source, target)
    }
    #[inline]
    fn expand(&mut self, section: InputSectionId, found: &mut Vec<InputSectionId>) {
        self.threads.expand(section, found);
    }
}

impl Passes for LateMarks<'_, '_> {
    fn follow_groups(&mut self, groups: &[ArmedFdeGroup]) -> Vec<InputSectionId> {
        self.threads.follow_groups(groups)
    }
    fn drain(&mut self, worklist: Vec<InputSectionId>) {
        self.threads.drain(worklist);
    }
    fn waiting(&self, groups: &[ArmedFdeGroup]) -> Vec<Waiting> {
        self.threads.waiting(groups)
    }
}

/// The late roots are kept whatever they are.
impl Roots for LateMarks<'_, '_> {
    fn is_root(&self, _: InputSectionId) -> bool {
        true
    }
    fn mark(&mut self, section: InputSectionId) -> bool {
        self.live.mark_root(section)
    }
}

impl Late for LateMarks<'_, '_> {
    fn mark_named(&mut self) -> Vec<InputSectionId> {
        let mut named = bald_gc_state::kept_metadata_targets(self.live, self.files, self.resolution, self.discarded);
        self.scans += 1;
        let chase = self.scans > METADATA_SCANS && named.iter().any(|&section| !self.live.get(section));
        let waiting = chase.then(|| bald_gc_state::waiting_metadata(self.live, self.files, self.discarded));
        named.retain(|&section| self.live.mark(section));
        if let Some(waiting) = waiting {
            self.chase_metadata(waiting, &mut named);
        }
        named
    }
}

/// `dead_globals` for every global, from the walk's note of each section
/// definition's section (`def_sections`), not only referenced ones.
fn recorded_dead_globals(
    par: &bald_par::Par,
    resolution: &Resolution<'_>,
    sections: &[u32],
    pre: &GcPre<'_>,
    live: &Live,
) -> Vec<u64> {
    let mut dead = vec![0u64; sections.len().div_ceil(64)];
    par.iter_mut(&mut dead).enumerate().for_each(|(word, bits)| {
        let at = word * 64..((word + 1) * 64).min(sections.len());
        for (offset, (&section, global)) in sections[at.clone()].iter().zip(&resolution.globals[at]).enumerate() {
            let (Some(index), Definition::Section(r)) = (section.checked_sub(1), &global.def) else { continue };
            let section = InputSectionId::new(r.file, SectionId::from_usize_unchecked(index as usize));
            if sweeps(live, pre.collectable[r.file.index()], section) {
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
fn dead_globals(par: &bald_par::Par, cache: &TargetCache<'_>, pre: &GcPre<'_>, live: &Live) -> Vec<u64> {
    let mut dead = vec![0u64; cache.len().div_ceil(64)];
    par.iter_mut(&mut dead).enumerate().for_each(|(word, bits)| {
        for slot in word * 64..((word + 1) * 64).min(cache.len()) {
            let Some(section) = cache.get(slot).and_then(GcTarget::section) else {
                continue;
            };
            if sweeps(live, pre.collectable[section.file().index()], section) {
                *bits |= 1 << (slot % 64);
            }
        }
    });
    dead
}
