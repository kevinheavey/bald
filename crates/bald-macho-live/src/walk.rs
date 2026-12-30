//! Everything that the roots of a link lead to. Atoms and names are marked once, in any order.
use crate::graph::{Graph, Marks, push_all};
use bald_macho_ids::AtomId;
use bald_macho_names::NameId;
use bald_par::{Par, Scope};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

/// A worker with twice as many atoms leaves half to others.
const BATCH: usize = 64;

/// A worker's part in the walk.
pub(crate) trait Worker {
    /// Push the atoms that `atom` is the first to reach.
    fn expand(&mut self, atom: AtomId, stack: &mut Vec<AtomId>);
    /// Whether there are others.
    fn shares(&self) -> bool;
    /// Leave atoms to others.
    fn spawn(&mut self, work: Vec<AtomId>);
    /// Bring in what the atoms at the end of `stack` need soon.
    fn prefetch(&self, stack: &[AtomId]);
}

/// Expand the atoms of `stack` and all that they lead to, or leave them to others. A narrow
/// chain never spawns a task or waits for other chains to reach its depth.
#[inline(always)]
pub(crate) fn visit(worker: &mut impl Worker, mut stack: Vec<AtomId>) {
    loop {
        while stack.len() >= 2 * BATCH && worker.shares() {
            let half = stack.split_off(stack.len() / 2);
            worker.spawn(half);
        }
        let Some(atom) = stack.pop() else { return };
        worker.prefetch(&stack);
        worker.expand(atom, &mut stack);
    }
}

/// What [`settle`] asks of a walk.
pub(crate) trait Rounds {
    /// Expand marked atoms and all that they lead to. Those of `support` that this gives a reason to live may join.
    fn run(&mut self, frontier: Vec<AtomId>, support: &[AtomId]);
    fn is_marked(&self, atom: AtomId) -> bool;
    /// Whether `atom` refers to something live.
    fn supported(&self, atom: AtomId) -> bool;
    fn mark(&mut self, atom: AtomId);
}

/// Walk from the atoms of `frontier`, which are marked. An atom of `support` lives only once it
/// refers to something live, as ld64 decides: retry the unreached ones until none joins.
pub(crate) fn settle(rounds: &mut impl Rounds, mut frontier: Vec<AtomId>, mut support: Vec<AtomId>) {
    loop {
        rounds.run(frontier, &support);
        frontier = Vec::new();
        let mut rest = Vec::new();
        for atom in support {
            if !rounds.is_marked(atom) {
                if rounds.supported(atom) {
                    frontier.push(atom);
                } else {
                    rest.push(atom);
                }
            }
        }
        if frontier.is_empty() {
            return;
        }
        for &atom in &frontier {
            rounds.mark(atom);
        }
        support = rest;
    }
}

/// Published by the worker that first claimed the child. The traversal
/// joins the workers before reading any parent.
#[repr(transparent)]
struct Parent(AtomicU64);
impl Parent {
    fn unseen() -> Self {
        Self(AtomicU64::new(u64::MAX))
    }

    #[inline]
    fn record(&self, atom: AtomId) {
        let packed = (atom.object().index() as u64) << 32 | atom.section().index() as u64;
        self.0.store(packed, Relaxed);
    }

    #[inline]
    fn get(&self) -> Option<AtomId> {
        let packed = self.0.load(Relaxed);
        (packed != u64::MAX).then(|| AtomId::from_indices_unchecked((packed >> 32) as usize, packed as u32 as usize))
    }
}

/// The atoms and names that something live refers to.
pub(crate) struct Walk<'r, 'a> {
    graph: Graph<'r, 'a>,
    /// By object: the place of its first atom in `marks`.
    starts: Vec<usize>,
    marks: Vec<AtomicBool>,
    names: &'r [AtomicBool],
    /// For `-why_live`: what first reached each atom.
    parents: Option<Vec<Parent>>,
    round: usize,
}

/// Set a flag: whether it was not set before.
#[inline(always)]
fn set(flag: &AtomicBool) -> bool {
    // Most references are to atoms already marked; reading first leaves
    // their cache lines shared instead of pulling them to every core.
    !flag.load(Relaxed) && !flag.swap(true, Relaxed)
}

/// The marks as a worker sees them.
struct Shared<'w, 'r, 'a>(&'w Walk<'r, 'a>);

impl Marks for Shared<'_, '_, '_> {
    #[inline(always)]
    fn reach(&mut self, atom: AtomId) -> bool {
        self.0.reach(atom)
    }
    #[inline(always)]
    fn name(&mut self, name: NameId) -> bool {
        self.0.names.get(name.index()).is_some_and(set)
    }
}

/// A worker of the scope that [`Walk::run`] opens.
struct Spawner<'b, 's, 'r, 'a> {
    walk: &'s Walk<'r, 'a>,
    scope: Scope<'b, 's>,
}

impl<'s, 'r: 's, 'a: 's> Worker for Spawner<'_, 's, 'r, 'a> {
    #[inline(always)]
    fn expand(&mut self, atom: AtomId, stack: &mut Vec<AtomId>) {
        self.walk.graph.expand(atom, &mut Shared(self.walk), stack);
    }
    #[inline(always)]
    fn shares(&self) -> bool {
        rayon::current_num_threads() > 1
    }
    fn spawn(&mut self, work: Vec<AtomId>) {
        let walk = self.walk;
        self.scope.spawn(move |_, scope| visit(&mut Spawner { walk, scope }, work));
    }
    #[inline(always)]
    fn prefetch(&self, stack: &[AtomId]) {
        let section = |atom: AtomId| &self.walk.graph.objects[atom.object().index()].sections[atom.section().index()];
        // The section of an atom, and the relocations of one whose section was brought in before.
        if let [.., atom, _, _, _] = *stack {
            bald_parallel_write::prefetch_read(section(atom));
        }
        if let [.., atom, _] = *stack
            && let Some(first) = section(atom).relocs.first()
        {
            bald_parallel_write::prefetch_read(first);
        }
    }
}

/// Learns whether an atom refers to something live, and marks nothing.
struct Asking<'w, 'r, 'a> {
    walk: &'w Walk<'r, 'a>,
    live: bool,
}

impl Marks for Asking<'_, '_, '_> {
    fn reach(&mut self, atom: AtomId) -> bool {
        self.live |= self.walk.is_marked(atom);
        false
    }
    fn name(&mut self, name: NameId) -> bool {
        // A name without an atom, such as a dylib's, is live once something live refers to it too.
        self.live |= self.walk.names.get(name.index()).is_some_and(|name| name.load(Relaxed));
        true
    }
}

/// What an atom of a live_support section waits for.
#[derive(PartialEq, Eq, Hash)]
enum Reason {
    Atom(AtomId),
    Name(NameId),
}

/// By reason, the places in `support` of the atoms that wait for it.
type Waiting = FxHashMap<Reason, Vec<usize>>;

/// Notes all that an atom refers to.
struct Noting<'w> {
    at: usize,
    waiting: &'w mut Waiting,
}

impl Marks for Noting<'_> {
    fn reach(&mut self, atom: AtomId) -> bool {
        self.waiting.entry(Reason::Atom(atom)).or_default().push(self.at);
        false
    }
    fn name(&mut self, name: NameId) -> bool {
        self.waiting.entry(Reason::Name(name)).or_default().push(self.at);
        true
    }
}

/// Marks as [`Shared`] does, and leaves in `joined` what each new mark lets live.
struct Waking<'w, 'r, 'a> {
    walk: &'w Walk<'r, 'a>,
    support: &'w [AtomId],
    waiting: Waiting,
    joined: Vec<usize>,
}

impl Waking<'_, '_, '_> {
    fn wake(&mut self, reason: Reason) {
        self.joined.extend(self.waiting.remove(&reason).into_iter().flatten());
    }
}

impl Marks for Waking<'_, '_, '_> {
    fn reach(&mut self, atom: AtomId) -> bool {
        self.walk.reach(atom)
    }
    fn name(&mut self, name: NameId) -> bool {
        let new = Shared(self.walk).name(name);
        if new {
            self.wake(Reason::Name(name));
        }
        new
    }
}

impl Worker for Waking<'_, '_, '_> {
    fn expand(&mut self, atom: AtomId, stack: &mut Vec<AtomId>) {
        self.wake(Reason::Atom(atom));
        self.walk.graph.expand(atom, self, stack);
        let joined = self.joined.drain(..).map(|at| self.support[at]).collect();
        push_all(self, stack, joined);
    }
    fn shares(&self) -> bool {
        false
    }
    fn spawn(&mut self, _: Vec<AtomId>) {}
    fn prefetch(&self, _: &[AtomId]) {}
}

impl Waking<'_, '_, '_> {
    /// As [`Walk::trace`]. The rounds decide each atom's parent: whatever the live atoms
    /// reach comes first, then those that wait on any of it, in order.
    fn trace(&mut self, parents: &[Parent], mut frontier: Vec<AtomId>) {
        while !frontier.is_empty() {
            while !frontier.is_empty() {
                let mut found = Vec::new();
                for atom in frontier {
                    self.wake(Reason::Atom(atom));
                    let before = found.len();
                    self.walk.graph.expand(atom, self, &mut found);
                    for &child in &found[before..] {
                        parents[self.walk.at(child)].record(atom);
                    }
                }
                frontier = found;
            }
            self.joined.sort_unstable();
            frontier =
                (self.joined.drain(..).map(|at| self.support[at])).filter(|&atom| self.walk.reach(atom)).collect();
        }
    }
}

impl<'r, 'a> Walk<'r, 'a> {
    /// `names` has the names that are live from the start.
    pub(crate) fn new(graph: Graph<'r, 'a>, names: &'r [AtomicBool], record_parents: bool) -> Self {
        let mut starts = Vec::with_capacity(graph.objects.len());
        let mut atoms = 0;
        for object in graph.objects {
            starts.push(atoms);
            atoms += object.sections.len();
        }
        let marks = (0..atoms).map(|_| AtomicBool::new(false)).collect();
        let parents = record_parents.then(|| (0..atoms).map(|_| Parent::unseen()).collect());
        Self { graph, starts, marks, names, parents, round: 0 }
    }

    #[inline(always)]
    fn at(&self, atom: AtomId) -> usize {
        self.starts[atom.object().index()] + atom.section().index()
    }

    /// Mark `atom`: whether it was not marked.
    #[inline(always)]
    pub(crate) fn reach(&self, atom: AtomId) -> bool {
        set(&self.marks[self.at(atom)])
    }

    /// The marks and parents of all atoms, by object.
    pub(crate) fn finish(self) -> (Vec<AtomicBool>, Option<Vec<Option<AtomId>>>) {
        (self.marks, self.parents.map(|parents| parents.iter().map(Parent::get).collect()))
    }

    /// Breadth first, so that each parent is on a shortest path. On ordinary links
    /// only the closure matters, and workers can proceed independently.
    fn trace(&self, par: &Par, parents: &[Parent], mut frontier: Vec<AtomId>) {
        let visit = |&atom: &AtomId| {
            let mut found = Vec::new();
            self.graph.expand(atom, &mut Shared(self), &mut found);
            for &child in &found {
                parents[self.at(child)].record(atom);
            }
            found
        };
        while !frontier.is_empty() {
            frontier = if frontier.len() < 64 {
                frontier.iter().flat_map(visit).collect()
            } else {
                par.iter(&frontier).flat_map_iter(visit).collect()
            };
        }
    }
}

/// A walk, and the threads that it runs on.
pub(crate) struct Running<'w, 'r, 'a>(pub(crate) &'w Par, pub(crate) &'w mut Walk<'r, 'a>);

impl Rounds for Running<'_, '_, '_> {
    fn run(&mut self, frontier: Vec<AtomId>, support: &[AtomId]) {
        let walk = &*self.1;
        if walk.round == 3 {
            // Support atoms that wait on each other join one per round: past a
            // few rounds, let each newly live atom wake those that refer to it.
            let mut waiting = Waiting::default();
            for (at, &atom) in support.iter().enumerate() {
                walk.graph.refer(atom, &mut Noting { at, waiting: &mut waiting }, &mut Vec::new());
            }
            let mut waking = Waking { walk, support, waiting, joined: Vec::new() };
            match &walk.parents {
                Some(parents) => waking.trace(parents, frontier),
                None => visit(&mut waking, frontier),
            }
        } else if let Some(parents) = &walk.parents {
            walk.trace(self.0, parents, frontier);
        } else if !frontier.is_empty() {
            self.0.scope(|_, scope| visit(&mut Spawner { walk, scope }, frontier));
        }
        self.1.round += 1;
    }

    fn is_marked(&self, atom: AtomId) -> bool {
        self.1.is_marked(atom)
    }

    fn supported(&self, atom: AtomId) -> bool {
        let mut asking = Asking { walk: self.1, live: false };
        self.1.graph.refer(atom, &mut asking, &mut Vec::new());
        asking.live
    }

    fn mark(&mut self, atom: AtomId) {
        self.1.reach(atom);
    }
}

impl Walk<'_, '_> {
    fn is_marked(&self, atom: AtomId) -> bool {
        self.marks[self.at(atom)].load(Relaxed)
    }
}

#[test]
fn parent_preserves_both_coordinates_and_absence() {
    assert_eq!(size_of::<Parent>(), size_of::<u64>());
    let parent = Parent::unseen();
    assert_eq!(parent.get(), None);
    for atom in [AtomId::from_indices_unchecked(0, 0), AtomId::from_indices_unchecked(45, 123)] {
        std::thread::scope(|scope| {
            scope.spawn(|| parent.record(atom));
        });
        assert_eq!(parent.get(), Some(atom));
    }
}
