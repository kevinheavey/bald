pub mod folds;
mod peel;
pub mod retained;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};

/// Refinement only splits existing classes.
/// Input classes must name the earliest node in each exact initial partition;
/// dependencies must enumerate every node whose class can affect equality.
/// Hashes must agree for equal signatures; collisions are resolved by equality.
pub fn refine_classes<D: Iterator<Item = usize>>(
    par: &bald_par::Par,
    mut classes: Vec<u32>,
    dependencies: impl Fn(usize) -> D + Sync,
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
) -> Vec<u32> {
    // Without ordered targets only the full comparison can prove that
    // no class splits. Avoid a work list on one-pass graphs.
    if refine_once(par, &mut classes, &hash, &equal).is_empty() {
        return classes;
    }
    refine(par, classes, dependencies, hash, equal, |_, _| true)
}

/// Like [`refine_classes`] for ordered targets. Within one initial class,
/// equality must depend only on corresponding target classes. An iterator
/// may return node IDs directly, or `None` for static relocation sites
/// already checked by the initial partition.
pub fn refine_ordered<D: Iterator>(
    par: &bald_par::Par,
    classes: Vec<u32>,
    targets: impl Fn(usize) -> D + Sync,
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
) -> Vec<u32>
where
    D::Item: Copy + Into<Option<usize>>,
{
    refine_ordered_by(par, classes, targets, |_, _| false, Into::into, hash, equal)
}

/// Like [`refine_ordered`] for compact records. A `same_record` match
/// must imply the same candidate ID or two static slots, so both
/// decodes can be skipped. Distinct records may still refer to the
/// same target.
pub fn refine_ordered_by<D: Iterator>(
    par: &bald_par::Par,
    classes: Vec<u32>,
    targets: impl Fn(usize) -> D + Sync,
    same_record: impl Fn(D::Item, D::Item) -> bool + Sync,
    candidate: impl Fn(D::Item) -> Option<usize> + Sync,
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
) -> Vec<u32>
where
    D::Item: Copy,
{
    let dependencies = |node| targets(node).filter_map(&candidate);
    let can_split = |a, b| {
        // Pair by position before filtering. In particular, a run of
        // static relocations needn't be searched twice for the next ID.
        let (left, right) = (targets(a), targets(b));
        let (len, upper) = left.size_hint();
        if upper != Some(len) || right.size_hint() != (len, upper) {
            return true; // zip could hide an unmatched tail
        }
        left.zip(right).any(|(x, y)| {
            if same_record(x, y) {
                return false;
            }
            match (candidate(x), candidate(y)) {
                // If a and b were to split for the first time, they would
                // still agree on calls to themselves or each other in the
                // preceding round. Look for another cause.
                (Some(x), Some(y)) => x != y && !((x == a && y == b) || (x == b && y == a)),
                (None, None) => false,
                _ => true,
            }
        })
    };
    refine(par, classes, dependencies, hash, equal, can_split)
}

fn refine<D: Iterator<Item = usize>>(
    par: &bald_par::Par,
    mut classes: Vec<u32>,
    dependencies: impl Fn(usize) -> D + Sync,
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
    can_split: impl Fn(usize, usize) -> bool + Sync,
) -> Vec<u32> {
    let n = classes.len();
    assert!(u32::try_from(n).is_ok(), "partition node count exceeds u32");
    // A class keeps its earliest member on every split. A member with
    // no possible reason to split from that leader stays with it forever.
    // Keep only the other comparisons. If a member leaves, later rounds
    // compare it against its *new* leader. Leaders never need a comparison
    // of their own, but other nodes still see them as targets.
    let pending: Vec<u32> = par
        .iter(&classes)
        .enumerate()
        .with_min_len(1024)
        .filter_map(|(i, &first)| (i != first as usize && can_split(i, first as usize)).then_some(i as u32))
        .collect();
    if pending.is_empty() {
        return classes;
    }
    let mut changed = Vec::new();
    for _ in 0..SCANS {
        changed = compare_again(par, par.iter(&pending).map(|&i| i as usize), &mut classes, &hash, &equal);
        if changed.is_empty() {
            return classes;
        }
    }
    let (active, mut live) = pending_classes(par, &classes, &pending);
    drop(pending);
    if active.is_empty() {
        return classes;
    }
    // A node the last pass changed may now be alone in its class, but its
    // dependents still see that change, so edges into it are kept.
    for &node in &changed {
        live[node] = true;
    }
    // A compact reverse adjacency index avoids one allocation per candidate.
    // Settled classes need no outgoing work and, unless just changed,
    // no incoming work. Repeated edges are harmless; class scheduling dedups,
    // and the order within one target's dependents never matters: scheduling
    // visits whole classes and sorts the next active set. Both passes over the
    // edges therefore run in parallel.
    let live_target = |target: usize| live[target];
    let counts: Vec<AtomicU32> = par.into_iter(0..=n).map(|_| AtomicU32::new(0)).collect();
    par.iter(&active).for_each(|&node| {
        for target in dependencies(node) {
            if live_target(target) {
                counts[target + 1].fetch_add(1, Ordering::Relaxed);
            }
        }
    });
    let mut offsets: Vec<usize> = par.into_iter(counts).map(|count| count.into_inner() as usize).collect();
    prefix_sums(par, &mut offsets);
    let slots: Vec<AtomicU32> = par.into_iter(0..offsets[n]).map(|_| AtomicU32::new(0)).collect();
    let cursors: Vec<AtomicUsize> = par.iter(&offsets[..n]).map(|&offset| AtomicUsize::new(offset)).collect();
    par.iter(&active).for_each(|&node| {
        for target in dependencies(node) {
            if live_target(target) {
                let at = cursors[target].fetch_add(1, Ordering::Relaxed);
                slots[at].store(node as u32, Ordering::Relaxed);
            }
        }
    });
    drop(cursors);
    let dependents: Vec<u32> = par.into_iter(slots).map(AtomicU32::into_inner).collect();
    drop(live);
    // Intrusive membership lists let a split rebuild only the classes visited
    // in this round. Every active class contains all its current members.
    let lists = Lists::new(par, n);
    lists.fill(par, &active, &classes);
    let mut scheduled = vec![false; n];
    let mut next_active = Vec::new();
    // Only the classes whose members' targets the last pass changed can
    // split; the rest already agree with it.
    let graph = Graph::new(&dependents, &offsets, n);
    let mut active = Vec::new();
    graph.schedule(par, &changed, &classes, &lists, &mut scheduled, &mut active);
    let mut visited = 0;
    while !active.is_empty() {
        // Classes that keep coming back whole make every round cost their
        // size. Ordinary graphs settle sooner, in these parallel rounds.
        visited += active.len();
        if visited > 16 * n {
            peel::finish(par, &mut classes, &graph, changed, &hash, &equal);
            return classes;
        }
        lists.clear(par, &active, &classes);
        changed = compare_again(par, par.iter(&active).copied(), &mut classes, &hash, &equal);
        if changed.is_empty() {
            break;
        }
        lists.fill(par, &active, &classes);
        graph.schedule(par, &changed, &classes, &lists, &mut scheduled, &mut next_active);
        std::mem::swap(&mut active, &mut next_active);
    }
    classes
}

// Most graphs settle before the cost of constructing a reverse graph
// pays off. Bound repeated scans for deep chains, then schedule by edges.
const SCANS: usize = 10;

/// The node bound checked at refinement entry leaves the final u32 for
/// an empty list. Only actual nodes may index the next-member column.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
struct Member(u32);
impl Member {
    const END: Self = Self(u32::MAX);
    #[inline]
    fn at(node: usize) -> Self {
        debug_assert!(node < u32::MAX as usize);
        Self(node as u32)
    }
    #[inline]
    fn index(self) -> Option<usize> {
        (self != Self::END).then_some(self.0 as usize)
    }
}

/// Each class's members, in no particular order.
struct Lists {
    heads: Vec<AtomicU32>,
    next: Vec<AtomicU32>,
}
impl Lists {
    fn new(par: &bald_par::Par, n: usize) -> Self {
        let empty = || par.into_iter(0..n).map(|_| AtomicU32::new(Member::END.0)).collect();
        Self { heads: empty(), next: empty() }
    }
    fn fill(&self, par: &bald_par::Par, nodes: &[usize], classes: &[u32]) {
        par.iter(nodes).with_min_len(1024).for_each(|&node| {
            let rest = self.heads[classes[node] as usize].swap(Member::at(node).0, Ordering::Relaxed);
            self.next[node].store(rest, Ordering::Relaxed);
        });
    }
    fn clear(&self, par: &bald_par::Par, nodes: &[usize], classes: &[u32]) {
        par.iter(nodes).with_min_len(1024).for_each(|&node| {
            self.heads[classes[node] as usize].store(Member::END.0, Ordering::Relaxed);
        });
    }
    #[inline]
    fn after(&self, node: usize) -> Option<usize> {
        Member(self.next[node].load(Ordering::Relaxed)).index()
    }
    /// The class's first member here, if it has another.
    #[inline]
    fn shared_head(&self, class: usize) -> Option<usize> {
        let head = Member(self.heads[class].load(Ordering::Relaxed)).index()?;
        self.after(head).map(|_| head)
    }
    fn members(&self, head: usize) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(Some(head), |&node| self.after(node))
    }
}

/// Each node's dependents, by reverse edge.
struct Graph<'a> {
    dependents: &'a [u32],
    offsets: &'a [usize],
}

impl<'a> Graph<'a> {
    fn new(dependents: &'a [u32], offsets: &'a [usize], nodes: usize) -> Self {
        // The prefix sum supplies monotone offsets and the allocation length.
        debug_assert_eq!(offsets.len(), nodes + 1);
        debug_assert_eq!(offsets[nodes], dependents.len());
        Self { dependents, offsets }
    }
    #[inline]
    fn dependents_of(&self, target: usize) -> &[u32] {
        &self.dependents[self.offsets[target]..self.offsets[target + 1]]
    }
    /// Replace `out` with every member of each shared class a dependent of
    /// `changed` belongs to, in node order.
    fn schedule(
        &self,
        par: &bald_par::Par,
        changed: &[usize],
        classes: &[u32],
        lists: &Lists,
        scheduled: &mut [bool],
        out: &mut Vec<usize>,
    ) {
        out.clear();
        // Chrome's first round schedules from a million changed nodes.
        if changed.len() >= 1 << 14 {
            self.schedule_parallel(par, changed, classes, lists, out);
            return;
        }
        for &target in changed {
            for &dependent in self.dependents_of(target) {
                let class = classes[dependent as usize] as usize;
                if scheduled[class] {
                    continue;
                }
                let Some(head) = lists.shared_head(class) else { continue };
                scheduled[class] = true;
                out.extend(lists.members(head));
            }
        }
        // Partition IDs must still choose the earliest original input node,
        // independently of reverse-edge order and which class changed first.
        par.sort_unstable(out);
        for &node in out.iter() {
            scheduled[classes[node] as usize] = false;
        }
    }
}

impl Graph<'_> {
    /// `schedule` for many changed nodes: claim each class once, then
    /// gather and sort the claimed classes' members in parallel.
    fn schedule_parallel(
        &self,
        par: &bald_par::Par,
        changed: &[usize],
        classes: &[u32],
        lists: &Lists,
        out: &mut Vec<usize>,
    ) {
        let claimed: Vec<AtomicBool> = par.into_iter(0..classes.len()).map(|_| AtomicBool::new(false)).collect();
        let shared: Vec<usize> = par
            .iter(changed)
            .flat_map_iter(|&target| self.dependents_of(target).iter())
            .filter_map(|&dependent| {
                let class = classes[dependent as usize] as usize;
                let head = lists.shared_head(class)?;
                (!claimed[class].load(Ordering::Relaxed) && !claimed[class].swap(true, Ordering::Relaxed))
                    .then_some(head)
            })
            .collect();
        *out = par.iter(&shared).flat_map_iter(|&head| lists.members(head)).collect();
        par.sort_unstable(out);
    }
}
/// Split each of `classes` by exact equality, once. Returns the nodes whose
/// class changed, in order. `hash` and `equal` may read the classes.
pub fn split_classes(
    par: &bald_par::Par,
    classes: &mut [u32],
    hash: impl Fn(usize, &[u32]) -> u64 + Sync,
    equal: impl Fn(usize, usize, &[u32]) -> bool + Sync,
) -> Vec<usize> {
    refine_once(par, classes, &hash, &equal)
}
fn refine_once(
    par: &bald_par::Par,
    classes: &mut [u32],
    hash: &(impl Fn(usize, &[u32]) -> u64 + Sync),
    equal: &(impl Fn(usize, usize, &[u32]) -> bool + Sync),
) -> Vec<usize> {
    let n = classes.len();
    assert!(u32::try_from(n).is_ok(), "partition node count exceeds u32");
    compare_again(par, par.into_iter(0..n), classes, hash, equal)
}

/// All members that differ from their current leader, in node order.
/// Every other member stays with the leader, including any omitted
/// because their targets are identical to its own. Both the input
/// and its parallel filter preserve node order, so the first member
/// leaving for a new class is its earliest.
fn compare_again(
    par: &bald_par::Par,
    nodes: impl IndexedParallelIterator<Item = usize>,
    classes: &mut [u32],
    hash: &(impl Fn(usize, &[u32]) -> u64 + Sync),
    equal: &(impl Fn(usize, usize, &[u32]) -> bool + Sync),
) -> Vec<usize> {
    let changed: Vec<_> = nodes
        .with_min_len(1024)
        .filter_map(|i| {
            let first = classes[i] as usize;
            (i != first && !equal(i, first, classes)).then_some(i)
        })
        .collect();
    // At most one departure per old class needs no grouping. Strictly
    // increasing leaders prove this cheaply for runs of adjacent pairs.
    if changed.windows(2).all(|w| classes[w[0]] < classes[w[1]]) {
        for &node in &changed {
            classes[node] = node as u32;
        }
        return changed;
    }
    let (next, _) = partition(
        par,
        changed.len(),
        |i| hash(changed[i], classes),
        |a, b| classes[changed[a]] == classes[changed[b]] && equal(changed[a], changed[b], classes),
    );
    for (i, &node) in changed.iter().enumerate() {
        classes[node] = changed[next[i] as usize] as u32;
    }
    changed
}

/// Only classes with a pending nonleader can still split. Include
/// *all* their members: `peel` may rename even the leader's piece.
fn pending_classes(par: &bald_par::Par, classes: &[u32], pending: &[u32]) -> (Vec<usize>, Vec<bool>) {
    let n = classes.len();
    let shared: Vec<AtomicBool> = par.into_iter(0..n).map(|_| AtomicBool::new(false)).collect();
    par.iter(pending).for_each(|&node| {
        let class = classes[node as usize];
        if node != class && !shared[class as usize].load(Ordering::Relaxed) {
            shared[class as usize].store(true, Ordering::Relaxed);
        }
    });
    let live: Vec<bool> = par.iter(classes).map(|&class| shared[class as usize].load(Ordering::Relaxed)).collect();
    let active = par.into_iter(0..n).filter(|&node| live[node]).collect();
    (active, live)
}

/// Replace each value with the sum of it and every value before it.
fn prefix_sums(par: &bald_par::Par, values: &mut [usize]) {
    const CHUNK: usize = 1 << 16;
    let totals: Vec<usize> = par
        .chunks_mut(values, CHUNK)
        .map(|chunk| {
            let mut sum = 0;
            for value in chunk {
                sum += *value;
                *value = sum;
            }
            sum
        })
        .collect();
    let mut base = 0;
    let bases: Vec<usize> = totals
        .iter()
        .map(|total| {
            let start = base;
            base += total;
            start
        })
        .collect();
    par.chunks_mut(values, CHUNK)
        .zip(bases)
        .for_each(|(chunk, base)| chunk.iter_mut().for_each(|value| *value += base));
}

/// Hash groups are compared serially within a shard.
pub const SHARDS: usize = 256;

/// Hashes nodes `0..n` in parallel batches, each splitting its `(hash,
/// node)` pairs by the hash's top byte into [`SHARDS`] shards. Batches are in
/// node order, as are the nodes within each batch's shards.
pub fn hash_shards(
    par: &bald_par::Par,
    n: usize,
    hash: &(impl Fn(usize) -> u64 + Sync),
) -> Vec<[Vec<(u64, u32)>; SHARDS]> {
    // Hashing a candidate walks its relocation targets, so batches scale
    // with the thread count.
    let batch = n.div_ceil(rayon::current_num_threads() * 4).max(1024);
    par.into_iter(0..n)
        .step_by(batch)
        .map(|start| {
            let mut shards: [Vec<(u64, u32)>; SHARDS] = std::array::from_fn(|_| Vec::new());
            // Generate this batch's node IDs without a temporary index vector.
            for i in start..start + (n - start).min(batch) {
                let hash = hash(i);
                shards[(hash >> 56) as usize].push((hash, i as u32));
            }
            shards
        })
        .collect()
}

/// Partition at most u32::MAX nodes by exact equality, using hashes as buckets.
/// Equal nodes must have equal hashes. Class IDs are the earliest member's
/// node ID, making output deterministic.
// Intrusive collision lists keep the common one-class-per-hash case allocation-free.
pub fn partition(
    par: &bald_par::Par,
    n: usize,
    hash: impl Fn(usize) -> u64 + Sync,
    equal: impl Fn(usize, usize) -> bool + Sync,
) -> (Vec<u32>, usize) {
    assert!(u32::try_from(n).is_ok(), "partition node count exceeds u32");
    // A place in the table fits the class it becomes.
    if !(16384..=1 << 31).contains(&n) || rayon::current_num_threads() == 1 {
        return partition_serial(par, n, hash, equal);
    }
    // Each hash's first node. Equality is left to a pass over all the nodes,
    // so that no thread compares a large class alone.
    let mut classes = first_of_each_hash(par, n, &hash);
    // The few that only share the hash of its first node, in node order.
    let others: Vec<usize> = par
        .iter(&classes)
        .enumerate()
        .with_min_len(64)
        .filter_map(|(node, &first)| (node != first as usize && !equal(node, first as usize)).then_some(node))
        .collect();
    let (found, _) = partition_serial(
        par,
        others.len(),
        |at| u64::from(classes[others[at]]),
        |a, b| classes[others[a]] == classes[others[b]] && equal(others[a], others[b]),
    );
    for (&node, first) in others.iter().zip(found) {
        classes[node] = others[first as usize] as u32;
    }
    let count =
        par.iter(&classes).enumerate().with_min_len(4096).filter(|&(node, &first)| node == first as usize).count();
    (classes, count)
}

/// Each node's first node with the same hash, or with one that a table which
/// keeps 31 bits of each hash cannot tell from it.
///
/// Nodes share the table, and none is moved: sorting them, or handing them
/// out to maps by their hash, writes each several times.
fn first_of_each_hash(par: &bald_par::Par, n: usize, hash: &(impl Fn(usize) -> u64 + Sync)) -> Vec<u32> {
    // A place holds part of a hash, never zero, above the first node with it.
    let places = bytemuck::allocation::zeroed_vec::<AtomicU64>((n + n / 2).next_power_of_two());
    let mask = places.len() - 1;
    let add = |node: usize| {
        // Callers' hashes may be weak in any one part.
        let wide = u128::from(hash(node) ^ 0x51_7c_c1_b7_27_22_0a_95) * 0x9e37_79b9_7f4a_7c15;
        let mixed = wide as u64 ^ (wide >> 64) as u64;
        let new = (mixed | 1 << 32) & !0xffff_ffff | node as u64;
        let mut at = mixed as usize & mask;
        loop {
            let place = &places[at];
            let mut found = place.load(Ordering::Relaxed);
            if found == 0 {
                match place.compare_exchange(0, new, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => return at as u32,
                    Err(other) => found = other,
                }
            }
            if found >> 32 == new >> 32 {
                // Load first: a large class would otherwise contend here.
                if new < found {
                    place.fetch_min(new, Ordering::Relaxed);
                }
                return at as u32;
            }
            at = (at + 1) & mask;
        }
    };
    let mut classes: Vec<u32> = par.into_iter(0..n).with_min_len(256).map(add).collect();
    par.iter_mut(&mut classes).with_min_len(4096).for_each(|class| {
        *class = places[*class as usize].load(Ordering::Relaxed) as u32;
    });
    classes
}

fn partition_serial(
    par: &bald_par::Par,
    n: usize,
    hash: impl Fn(usize) -> u64 + Sync,
    equal: impl Fn(usize, usize) -> bool,
) -> (Vec<u32>, usize) {
    let mut buckets: FxHashMap<u64, u32> = FxHashMap::default();
    let mut next = vec![u32::MAX; n];
    let mut classes = vec![0; n];
    let mut count = 0;
    // Hashing code and relocation targets dominates large refinement rounds.
    // Comparisons and representative assignment stay in input order so hashes
    // remain only accelerators and the earliest equivalent section still wins.
    let hashes = (n >= 1024).then(|| par.into_iter(0..n).with_min_len(256).map(&hash).collect::<Vec<_>>());
    for i in 0..n {
        let value = hashes.as_ref().map_or_else(|| hash(i), |values| values[i]);
        let head = buckets.entry(value).or_insert(u32::MAX);
        classes[i] = representative(i, head, &mut next, &mut count, &equal);
    }
    (classes, count)
}

#[inline(always)]
fn representative(
    i: usize,
    head: &mut u32,
    next: &mut [u32],
    count: &mut usize,
    equal: &impl Fn(usize, usize) -> bool,
) -> u32 {
    let mut representative = *head;
    while representative != u32::MAX && !equal(i, representative as usize) {
        representative = next[representative as usize];
    }
    if representative == u32::MAX {
        representative = i as u32;
        next[i] = *head;
        *head = representative;
        *count += 1;
    }
    representative
}

#[test]
fn parallel_partition_preserves_exact_classes_under_hash_collisions() {
    let n = 20000;
    let hash = |_: usize| 7;
    let equal = |a: usize, b: usize| a % 127 == b % 127;
    let expected = bald_test_support_par::par(|par| partition_serial(par, n, hash, equal));
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let actual = bald_test_support_par::install(&pool, |par| partition(par, n, hash, equal));
    assert_eq!(actual, expected);
    assert_eq!(actual.1, 127);
}

#[test]
fn parallel_partition_agrees_with_the_serial_one() {
    let n = 50_000;
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    // Hashes that differ only in their high or low bits, and some that
    // unequal nodes share.
    for shift in [0, 20, 44] {
        for (kinds, shared) in [(n, 1), (30_000, 1), (30_000, 3), (17, 1)] {
            let kind = |node: usize| node * 7919 % kinds;
            let hash = |node: usize| ((kind(node) / shared) as u64) << shift;
            let equal = |a: usize, b: usize| kind(a) == kind(b);
            let expected = bald_test_support_par::par(|par| partition_serial(par, n, hash, equal));
            let actual = bald_test_support_par::install(&pool, |par| partition(par, n, hash, equal));
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn empty_single_and_shared_classes() {
    bald_test_support_par::par(|par| {
        let lists = Lists::new(par, 4);
        let classes = [0, 0, 2, 0];
        lists.fill(par, &[0, 1, 2, 3], &classes);
        assert_eq!([0, 1, 2].map(|class| lists.shared_head(class).is_some()), [true, false, false]);
        let mut members: Vec<_> = lists.members(lists.shared_head(0).unwrap()).collect();
        members.sort_unstable();
        assert_eq!(members, [0, 1, 3]);
        lists.clear(par, &[0, 1, 3], &classes);
        assert_eq!(lists.shared_head(0), None);
    });
    assert_eq!(size_of::<Member>(), size_of::<u32>());
    let graph = Graph::new(&[4, 5], &[0, 0, 2], 2);
    assert!(graph.dependents_of(0).is_empty());
    assert_eq!(graph.dependents_of(1), &[4, 5]);
}
