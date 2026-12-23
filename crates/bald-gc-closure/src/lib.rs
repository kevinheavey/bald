#![forbid(unsafe_code)]

//! The GC mark closure: ordinary edges drained by work stealing, then the
//! conditional FDE edges re-applied until nothing changes.
pub mod targets;

use bald_gc_edges::{GcEdge, GcEdgeTarget, GcFileEdges};
use bald_gc_pre::GcPre;
use bald_gc_state::{GroupRing, Live};
use bald_gc_unwind::{ArmedFdeGroup, ArmedFdes, Fde, Marks, expand_live_dependents, live_dependents};
use bald_input_types::{FileRef, InputSectionId};
use bald_par::Scope;
use bald_parallel_write::prefetch_read;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};

/// A resolved global edge target. Zero means unresolved; non-zero words pack
/// an [`InputSectionId`] plus one so the hot table stays one `u64` per entry.
#[repr(transparent)]
#[derive(Clone, Copy, bytemuck::Zeroable)]
pub struct GcTarget(u64);
impl GcTarget {
    pub const UNRESOLVED: Self = Self(0);

    /// The packed word, zero when unresolved.
    #[inline]
    pub fn raw(self) -> u64 {
        self.0
    }

    #[inline]
    pub fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    #[inline]
    pub fn resolved(section: InputSectionId) -> Self {
        Self(((u64::from(section.file().get()) << 32) | u64::from(section.section().get())) + 1)
    }

    #[inline]
    pub fn section(self) -> Option<InputSectionId> {
        let packed = self.0.checked_sub(1)?;
        Some(InputSectionId::from_u32((packed >> 32) as u32, packed as u32))
    }
}

const _: [(); 8] = [(); std::mem::size_of::<GcTarget>()];

/// Per-file graphs and target tables checked against the live input collection.
#[derive(Clone, Copy)]
pub struct GcGraphView<'a, 'link> {
    files: &'a [GcFileEdges<'link>],
    targets: &'a [&'link [GcTarget]],
    rings: &'a [GroupRing],
}

impl<'a, 'link> GcGraphView<'a, 'link> {
    pub fn new(
        pre: &'a GcPre<'link>,
        targets: &'a [&'link [GcTarget]],
        rings: &'a [GroupRing],
        files: &[FileRef],
    ) -> Self {
        assert_eq!(pre.per_file.len(), files.len());
        assert_eq!(targets.len(), files.len());
        for (graph, file) in pre.per_file.iter().zip(files) {
            assert_eq!(graph.section_count(), file.sections.len());
        }
        Self { files: &pre.per_file, targets, rings }
    }

    #[inline]
    fn section(self, section: InputSectionId) -> (&'link [GcEdge], &'link [GcTarget]) {
        let file = section.file().index();
        let input = section.section().index();
        let graph = self.files[file];
        let offsets = graph.offsets();
        let lo = offsets[input] as usize;
        let hi = offsets[input + 1] as usize;
        (&graph.edges()[lo..hi], self.targets[file])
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
        if let Some(edges) = graph.edges().get(lo as usize..hi as usize)
            && let Some(edge) = edges.first()
        {
            prefetch_read(edge);
        }
    }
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
    if let Some(next) = graph.rings.get(file.index()).and_then(|r| r.next(section.section())) {
        let t = InputSectionId::new(file, next);
        if live.mark_from(t, section) {
            out.push(t);
        }
    }
}

const BATCH: usize = 64;
/// One worker's share of [`drain_pre`]. `expand` adds what a batch newly marks
/// to an empty list, and `spawn` hands a batch to another worker.
#[inline]
fn chase(
    mut batch: Vec<InputSectionId>,
    expand: &mut impl FnMut(&[InputSectionId], Vec<InputSectionId>) -> Vec<InputSectionId>,
    spawn: &mut impl FnMut(Vec<InputSectionId>),
) {
    let mut found = Vec::new();
    loop {
        found.clear();
        found = expand(&batch, found);
        if found.is_empty() {
            return;
        }
        // Hand off all but one batch; carry on with the rest on this
        // worker, which keeps a deep narrow chase spawn-free.
        while found.len() > BATCH {
            spawn(found.split_off(found.len() - BATCH));
        }
        std::mem::swap(&mut batch, &mut found);
    }
}

/// Expand each section of a batch, and add what that newly marks to `found`.
#[inline]
fn expand_batch(
    graph: GcGraphView<'_, '_>,
    live: &Live,
    batch: &[InputSectionId],
    mut found: Vec<InputSectionId>,
) -> Vec<InputSectionId> {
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
    found
}

/// Drain a worklist to its fixpoint over the compact edges.
pub fn drain_pre(par: &bald_par::Par, graph: GcGraphView<'_, '_>, live: &Live, worklist: &mut Vec<InputSectionId>) {
    // Work-stealing traversal, no global rounds: level-synchronous rounds
    // are bound by their barriers and by edge-chasing latency, not by core
    // count. Each task expands a batch and spawns its successors, so a worker
    // that finds new nodes keeps going instead of waiting for a round.
    // `live.mark` is an atomic test-and-set and `expand_pre` pushes only what
    // it newly marked, so no node is ever expanded twice and the scope ends
    // exactly at the fixpoint. The live set is a reachability closure, so
    // traversal order cannot change it.
    if worklist.is_empty() {
        return;
    }
    fn go<'sc, 'link: 'sc>(
        sc: Scope<'_, 'sc>,
        graph: GcGraphView<'sc, 'link>,
        live: &'sc Live,
        batch: Vec<InputSectionId>,
    ) {
        chase(batch, &mut |batch, found| expand_batch(graph, live, batch, found), &mut |tail| {
            sc.spawn(move |_, sc| go(sc, graph, live, tail))
        });
    }
    let seed = std::mem::take(worklist);
    par.scope(|_, sc| {
        for chunk in seed.chunks(BATCH) {
            let batch = chunk.to_vec();
            sc.spawn(move |_, sc| go(sc, graph, live, batch));
        }
    });
}

/// Expand the newly live dependents of a single group immediately. A
/// successful activation can still leave the ordinary worklist empty.
#[inline]
pub fn activate_group(graph: GcGraphView<'_, '_>, live: &Live, group: &ArmedFdeGroup) -> (Vec<InputSectionId>, bool) {
    expand_live_dependents(group, &mut Activation { graph, live })
}

/// Atomic marks, whose new sections are expanded at once.
struct Activation<'a, 'g, 'l> {
    graph: GcGraphView<'g, 'l>,
    live: &'a Live,
}

impl Marks for Activation<'_, '_, '_> {
    #[inline]
    fn live(&self, section: InputSectionId) -> bool {
        self.live.get(section)
    }
    #[inline]
    fn mark(&mut self, source: InputSectionId, target: InputSectionId) -> bool {
        self.live.mark_from(target, source)
    }
    #[inline]
    fn expand(&mut self, section: InputSectionId, found: &mut Vec<InputSectionId>) {
        expand_pre(self.graph, self.live, section, found);
    }
}

// Multiple groups enqueue the newly marked dependents themselves.
// This path defers all ordinary expansion until after the join.
fn activate_groups(par: &bald_par::Par, live: &Live, groups: &[ArmedFdeGroup]) -> Vec<InputSectionId> {
    par.iter(groups)
        .flat_map_iter(|group| {
            let marked = |&(source, target): &(InputSectionId, InputSectionId)| live.mark_from(target, source);
            live_dependents(group, |func| live.get(func)).filter(marked).map(|(_, target)| target)
        })
        .collect()
}

/// Mark each live referrer's `__start_`/`__stop_` sections, a marker's only
/// once: `done` says, by where a range starts, which are marked.
fn activate_shared(live: &Live, group: &ArmedFdeGroup, done: &mut [bool], out: &mut Vec<InputSectionId>) {
    for fde in &group.fdes {
        let start = fde.lsda_start as usize;
        if fde.lsda_len != 0 && !done[start] && live.get(fde.func) {
            done[start] = true;
            out.extend(fde_targets(group, fde).iter().filter(|&&target| live.mark_from(target, fde.func)));
        }
    }
}

fn fde_targets<'a>(group: &'a ArmedFdeGroup, fde: &Fde) -> &'a [InputSectionId] {
    &group.lsdas[fde.lsda_start as usize..][..fde.lsda_len as usize]
}

/// Links whose conditional edges form longer chains than this, each edge
/// waiting for the one before, finish by [`chase_indexed`].
const SCANS: usize = 8;

/// Apply the conditional FDE edges (live function -> its LSDA chain) and
/// re-drain until nothing changes.
pub fn fde_fixpoint(
    par: &bald_par::Par,
    graph: GcGraphView<'_, '_>,
    live: &Live,
    fdes: &ArmedFdes,
    worklist: &mut Vec<InputSectionId>,
) {
    let (groups, shared) = fdes.groups.split_at(fdes.groups.len() - usize::from(fdes.start_stop));
    let mut done = vec![false; shared.iter().map(|group| group.lsdas.len()).sum()];
    for _ in 0..SCANS {
        // Atomic marking makes the closure independent of scan order.
        let mut activated = false;
        let mut found: Vec<InputSectionId> = if let [group] = groups {
            let (found, changed) = activate_group(graph, live, group);
            activated = changed;
            found
        } else {
            activate_groups(par, live, groups)
        };
        for group in shared {
            activate_shared(live, group, &mut done, &mut found);
        }
        if found.is_empty() && !activated {
            return;
        }
        worklist.extend(found);
        drain_pre(par, graph, live, worklist);
    }
    chase_indexed(par, graph, live, fdes, &mut done, worklist);
}

/// [`fde_fixpoint`] from a drained worklist, visiting each FDE once more: the
/// edges still waiting are looked up as their functions come alive.
#[cold]
fn chase_indexed(
    par: &bald_par::Par,
    graph: GcGraphView<'_, '_>,
    live: &Live,
    fdes: &ArmedFdes,
    done: &mut [bool],
    worklist: &mut Vec<InputSectionId>,
) {
    let mut waiting: Vec<(InputSectionId, u32, u32)> = par
        .iter(&fdes.groups)
        .enumerate()
        .flat_map_iter(|(at, group)| {
            let dead = group.fdes.iter().enumerate().filter(|(_, fde)| !live.get(fde.func));
            dead.map(move |(index, fde)| (fde.func, at as u32, index as u32))
        })
        .collect();
    par.sort_unstable(&mut waiting);
    let (groups, shared) = fdes.groups.split_at(fdes.groups.len() - usize::from(fdes.start_stop));
    worklist.extend(activate_groups(par, live, groups));
    for group in shared {
        activate_shared(live, group, done, worklist);
    }
    while let Some(section) = worklist.pop() {
        expand_pre(graph, live, section, worklist);
        let from = waiting.partition_point(|&(func, ..)| func < section);
        for &(func, at, index) in &waiting[from..] {
            if func != section {
                break;
            }
            let group = &fdes.groups[at as usize];
            let fde = &group.fdes[index as usize];
            if at as usize >= groups.len()
                && fde.lsda_len != 0
                && std::mem::replace(&mut done[fde.lsda_start as usize], true)
            {
                continue;
            }
            worklist.extend(fde_targets(group, fde).iter().filter(|&&target| live.mark_from(target, section)));
        }
    }
}
