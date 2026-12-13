#[cfg(kani)]
use super::activate_groups;
use super::{
    ArmedFdeGroup, ArmedFdes, Fde, GcEdge, GcFileEdges, GcGraphView, GcPre, GcTarget, InputSectionId, Live, SectionId,
    activate_group, drain_pre, fde_fixpoint, group_ring,
};

include!("file.rs");
include!("groups.rs");
#[cfg(kani)]
include!("serial.rs");

// Nodes A-D are sections 1-4. Keep section 0 separate from the graph.
// A and B form a group. B -> C -> D are conditional dependencies.
// C may resolve a global back to A, and D can have a local edge to B.
const A: u8 = 1;
const B: u8 = 2;
const C: u8 = 4;
const D: u8 = 8;

// Relax all edges simultaneously. Every reachable node has a simple path
// with at most three edges, independently of queue or scan order.
fn least_closed_set(roots: u8, global: bool, local: bool) -> u8 {
    let mut reached = roots;
    for _ in 0..3 {
        let old = reached;
        if old & (A | B) != 0 {
            reached |= A | B;
        }
        if old & B != 0 {
            reached |= C;
        }
        if old & C != 0 {
            reached |= D;
            if global {
                reached |= A;
            }
        }
        if old & D != 0 && local {
            reached |= B;
        }
    }
    reached
}

// A and B form the only ordinary cycle. Every ordinary edge goes
// directly into it, so any incoming reference closes the entire pair.
fn ordinary(roots: u8, global: bool, local: bool) -> u8 {
    if roots & (A | B) != 0 || global && roots & C != 0 || local && roots & D != 0 { roots | A | B } else { roots }
}

// Unqueued live nodes must already have all their immediate ordinary
// successors marked. Pending nodes are listed in section order.
fn admissible(live: u8, pending: u8, global: bool, local: bool) -> bool {
    let done = live & !pending;
    pending & !live == 0
        && (done & A == 0 || live & B != 0)
        && (done & B == 0 || live & A != 0)
        && (done & C == 0 || !global || live & A != 0)
        && (done & D == 0 || !local || live & B != 0)
}

fn frontier_ids(mask: u8) -> Vec<InputSectionId> {
    let mut ids = Vec::new();
    for i in 0..4 {
        if mask & (1 << i) != 0 {
            ids.push(node(i + 1));
        }
    }
    ids
}

// One serial scan can activate either C -> D or B -> C, never both.
// The second edge only makes C live after its own trigger was tested.
// Return the final bits and any newly queued ordinary successor.
fn activation(before: u8, global: bool, local: bool) -> (u8, Option<u32>) {
    if before & C != 0 && before & D == 0 {
        if local && before & B == 0 { (before | D | B, Some(2)) } else { (before | D, None) }
    } else if before & B != 0 && before & C == 0 {
        if global && before & A == 0 { (before | C | A, Some(1)) } else { (before | C, None) }
    } else {
        (before, None)
    }
}

fn node(i: u32) -> InputSectionId {
    InputSectionId::from_u32(0, i)
}

fn mark(live: &Live, mask: u8) {
    for i in 0..4 {
        if mask & (1 << i) != 0 {
            assert!(live.mark_root(node(i + 1)));
        }
    }
}

fn bits(live: &Live) -> u8 {
    assert!(!live.get(node(0)));
    let mut mask = 0u8;
    for i in 0..4 {
        if live.get(node(i + 1)) {
            mask |= 1 << i;
        }
    }
    mask
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Ordinary(u8),
    Activation,
    Complete,
    Split(bool),
}

fn check(roots: u8, global: bool, local: bool, phase: Phase) -> u8 {
    let storage = LinkStorage::new();
    #[cfg(kani)]
    let storage = std::mem::ManuallyDrop::new(storage);
    let sections = [<Shdr as bytemuck::Zeroable>::zeroed(); 5];
    let members = [SectionId::from_u32(1), SectionId::from_u32(2)];
    let groups = [ComdatGroup { confirm: 0, members: &members, sig_len: 1, shard: 0, comdat: true }];
    let object = file(&storage, &sections, &groups);
    let files = [&object];
    let rings = [group_ring(&files[0])];
    let live = Live::recording(&files, false);
    let edges = [GcEdge::global_dense(0), GcEdge::local(SectionId::from_u32(2))];
    let offsets = [0, 0, 0, 0, 1, 1 + u32::from(local)];
    let graph = GcFileEdges::validated(&edges[..1 + usize::from(local)], &offsets, 5).unwrap();
    let pre = GcPre {
        per_file: vec![graph],
        referenced: vec![],
        rank: vec![],
        fdes: vec![],
        fde_groups: vec![],
        pinned: vec![],
        personalities: vec![],
        collectable: vec![&[0b11110]],
    };
    let targets = [if global { GcTarget::resolved(node(1)) } else { GcTarget(0) }];
    let tables = [targets.as_slice()];
    let graph = GcGraphView::new(&pre, &tables, &rings, &files);
    // Reverse the conditional chain. Reaching C via B requires another
    // activation pass even when expanding C adds nothing to the queue.
    let fdes = if let Phase::Split(reverse) = phase {
        partition(reverse)
    } else {
        ArmedFdes {
            groups: vec![ArmedFdeGroup {
                fdes: vec![
                    Fde { func: node(3), lsda_start: 0, lsda_len: 1 },
                    Fde { func: node(2), lsda_start: 1, lsda_len: 1 },
                ],
                lsdas: vec![node(4), node(3)],
            }],
        }
    };
    assert_eq!(graph.targets[0][0].section().is_some(), global);
    assert_eq!(graph.files[0].edges().len() == 2, local);
    mark(&live, roots);
    if phase == Phase::Activation {
        let (after, pending) = activation(roots, global, local);
        let (found, changed) = activate_group(graph, &live, &fdes.groups[0]);
        assert_eq!(changed, roots != after);
        assert_eq!(found.len(), usize::from(pending.is_some()));
        if let Some(target) = pending {
            assert!(found[0] == node(target));
        }
        assert_eq!(bits(&live), after);
        return after;
    }
    let (mut queue, expected) = if let Phase::Ordinary(pending) = phase {
        (frontier_ids(pending), ordinary(roots, global, local))
    } else {
        (frontier_ids(roots), least_closed_set(roots, global, local))
    };
    bald_test_support_par::par(|par| {
        drain_pre(par, graph, &live, &mut queue);
        assert!(queue.is_empty());
        if matches!(phase, Phase::Complete | Phase::Split(_)) {
            fde_fixpoint(par, graph, &live, &fdes, &mut queue);
        }
        assert!(queue.is_empty());
        assert_eq!(bits(&live), expected);
        #[cfg(not(kani))]
        {
            let mut discarded = [None];
            let counts = super::sweep_pre(par, &pre, &live, &files, &mut discarded);
            assert_eq!(counts, (4, 4 - expected.count_ones() as usize));
            for i in 0..4 {
                assert_eq!(discarded[0].as_ref().is_some_and(|mask| mask[i + 1]), expected & (1 << i) == 0);
            }
        }
    });
    expected
}

#[cfg(not(kani))]
#[test]
fn marked_and_swept_sections_match_transitive_closure() {
    for roots in 0..16 {
        for global in [false, true] {
            for local in [false, true] {
                check(roots, global, local, Phase::Complete);
                check(roots, global, local, Phase::Activation);
                check(roots, global, local, Phase::Split(false));
                check(roots, global, local, Phase::Split(true));
                for pending in 0..16 {
                    if admissible(roots, pending, global, local) {
                        check(roots, global, local, Phase::Ordinary(pending));
                    }
                }
            }
        }
    }
}

#[cfg(not(kani))]
#[test]
fn worker_count_does_not_change_the_sweep() {
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            for roots in 0..16 {
                for global in [false, true] {
                    for local in [false, true] {
                        for phase in [Phase::Complete, Phase::Split(false), Phase::Split(true)] {
                            check(roots, global, local, phase);
                        }
                    }
                }
            }
        });
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
#[kani::stub(std::vec::Vec::new, frontier)]
#[kani::stub(std::vec::Vec::push, enqueue)]
#[kani::stub(<[InputSectionId]>::to_vec, copy_batch)]
#[kani::unwind(6)]
fn ordinary_drain_consumes_every_reachable_seed() {
    let roots = kani::any::<u8>() & 15;
    let pending = kani::any::<u8>() & 15;
    let global = kani::any();
    let local = kani::any();
    kani::assume(admissible(roots, pending, global, local));
    let live = check(roots, global, local, Phase::Ordinary(pending));
    kani::cover!(roots == (B | C | D) && pending == B && live == 15, "queued B pulls in the missing group peer");
    kani::cover!(roots == C && global && live == (A | B | C), "ordinary global reaches the group");
    kani::cover!(pending == C | D && global && local && live == 15, "two roots pull in both peers");
}

// Both proofs build the same graph with the same two independent choices.
// Read them from the immutable table and assert the live set and worklist
// are in the domain of ordinary_drain_consumes_every_reachable_seed.
// Parent recording is off. Only the live bits and pending IDs are observed.
#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn verified_drain(_: &Par, graph: GcGraphView<'_, '_>, live: &Live, queue: &mut Vec<InputSectionId>) {
    let before = bits(live);
    let global = graph.targets[0][0].section().is_some();
    let local = graph.files[0].edges().len() == 2;
    let mut pending = 0u8;
    for &section in queue.iter() {
        let i = section.section().index();
        assert!((1..=4).contains(&i) && section.file().index() == 0);
        let bit = 1u8 << (i - 1);
        assert!(pending < bit);
        pending |= bit;
    }
    assert!(admissible(before, pending, global, local));
    let after = ordinary(before, global, local);
    mark(live, after & !before);
    // drain_pre takes the seed buffer. Keep the next frontier separate.
    *queue = Vec::new();
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
#[kani::stub(std::vec::Vec::new, frontier)]
#[kani::stub(std::vec::Vec::push, enqueue)]
#[kani::unwind(6)]
fn one_group_scan_preserves_order_and_pending_frontier() {
    let roots = kani::any::<u8>() & (A | B | C | D);
    let global = kani::any();
    let local = kani::any();
    let live = check(roots, global, local, Phase::Activation);
    kani::cover!(roots == (A | B) && live == (A | B | C), "reverse scan activates C but leaves D for the next round");
    kani::cover!(roots == C && local && live == (B | C | D), "D queues B");
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn verified_activation(graph: GcGraphView<'_, '_>, live: &Live, group: &ArmedFdeGroup) -> (Vec<InputSectionId>, bool) {
    // one_group_scan_preserves_order_and_pending_frontier checks this exact
    // reverse chain with every four-bit input and both choices of each edge.
    assert_eq!(group.fdes.len(), 2);
    assert_eq!(group.lsdas.len(), 2);
    for i in 0..2 {
        let fde = &group.fdes[i];
        assert!(fde.func == node(3 - i as u32));
        assert_eq!(fde.lsda_start as usize, i);
        assert_eq!(fde.lsda_len, 1);
        assert!(group.lsdas[i] == node(4 - i as u32));
    }
    let global = graph.targets[0][0].section().is_some();
    let local = graph.files[0].edges().len() == 2;
    let before = bits(live);
    let (after, pending) = activation(before, global, local);
    mark(live, after & !before);
    let mut found = Vec::new();
    if let Some(i) = pending {
        found.push(node(i));
    }
    (found, before != after)
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(drain_pre, verified_drain)]
#[kani::stub(activate_group, verified_activation)]
#[kani::stub(activate_groups, unexpected_split)]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
#[kani::stub(std::vec::Vec::new, frontier)]
#[kani::stub(std::vec::Vec::push, enqueue)]
#[kani::unwind(6)]
fn grouped_and_conditional_drain_matches_transitive_closure() {
    let roots = kani::any::<u8>() & 15;
    let global = kani::any();
    let local = kani::any();
    let live = check(roots, global, local, Phase::Complete);
    kani::cover!(roots == B | C && live == 15, "two roots close the chain");
    kani::cover!(roots == A && live == (A | B | C | D), "group arms a reverse chain without a queued successor");
    kani::cover!(roots == C && !global && local && live == (A | B | C | D), "conditional dependency queues a group");
    kani::cover!(roots == C && !global && !local && live == (C | D), "unresolved global leaves the group dead");
    kani::cover!(roots == C && global && !local && live == (A | B | C | D), "resolved global pulls in the group");
    kani::cover!(roots == D && !local && live == D, "a dependent alone cannot root its source");
}
