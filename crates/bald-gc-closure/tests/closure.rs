//! The closure over a two-section COMDAT group with conditional FDE edges
//! matches a direct transitive closure, and sweeping keeps exactly it.
use bald_elf_abi::{Rela, Shdr, Sym};
use bald_gc_closure::{GcTarget, MarkGraph, activate_group, drain_pre, fde_fixpoint};
use bald_gc_edges::{GcEdge, GcFileEdges};
use bald_gc_pre::GcPre;
use bald_gc_state::{Live, group_ring, sweep_pre};
use bald_gc_unwind::{ArmedFdeGroup, ArmedFdes, Fde};
use bald_input_relocations::RelaTables;
use bald_input_storage::LinkStorage;
use bald_input_types::{ComdatGroup, InputSectionId, NAME_SHARDS, ObjectFile, SectionId};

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

fn check(roots: u8, global: bool, local: bool, phase: Phase) {
    for borrowed in [false, true] {
        check_graph(roots, global, local, phase, borrowed);
    }
}

fn check_graph(roots: u8, global: bool, local: bool, phase: Phase, borrowed: bool) {
    let storage = LinkStorage::new();
    let sections = [<Shdr as bytemuck::Zeroable>::zeroed(); 5];
    let members = [SectionId::from_u32(1), SectionId::from_u32(2)];
    let groups = [ComdatGroup { confirm: 0, members: &members, sig_len: 1, shard: 0, comdat: true }];
    let mut object = file(&storage, &sections, &groups);
    let mut symbols = [<Sym as bytemuck::Zeroable>::zeroed(); 4];
    if borrowed {
        // C uses the second global. D uses an extended local section
        // index or an undefined local. Include repeated references.
        symbols[1].st_shndx = u16::MAX;
        object.first_global = 2;
        object.symbols = &symbols;
        object.shndx_ext = &[0, 2, 0, 0];
        let row = |index: u64| Rela { r_info: index << 32 | 1, r_addend: 0, r_offset: 0 };
        object.relas = RelaTables::empty().replaced(&storage, 5, 3, &[row(3); 12]).replaced(
            &storage,
            5,
            4,
            &[row(u64::from(local)); 8],
        );
    }
    let files = [&object];
    let rings = [group_ring(&files[0])];
    let live = Live::recording(&files, false);
    let edges = [GcEdge::global_dense(0), GcEdge::local(SectionId::from_u32(2))];
    let offsets = [0, 0, 0, 0, 1, 1 + u32::from(local)];
    let graph = if borrowed {
        GcFileEdges::validated(&[], &[0; 6], 5).unwrap().with_borrowed_sources(&[0b11110])
    } else {
        GcFileEdges::validated(&edges[..1 + usize::from(local)], &offsets, 5).unwrap()
    };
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
    let targets =
        [GcTarget::resolved(node(2)), if global { GcTarget::resolved(node(1)) } else { GcTarget::UNRESOLVED }];
    let tables = [&targets[usize::from(!borrowed)..]];
    let graph = MarkGraph::new(&pre, &tables, &rings, &files);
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
            start_stop: false,
        }
    };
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
        return;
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
            fde_fixpoint(par, graph, &live, &fdes);
        }
        assert!(queue.is_empty());
        assert_eq!(bits(&live), expected);
        {
            let mut discarded = [None];
            let counts = sweep_pre(par, &pre, &live, &files, &mut discarded);
            assert_eq!(counts, (4, 4 - expected.count_ones() as usize));
            for i in 0..4 {
                assert_eq!(discarded[0].as_ref().is_some_and(|mask| mask[i + 1]), expected & (1 << i) == 0);
            }
        }
    });
}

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

// The same two conditional edges as the serial scan, one per group.
fn partition(reverse: bool) -> ArmedFdes {
    let edge =
        |i| ArmedFdeGroup { fdes: vec![Fde { func: node(i), lsda_start: 0, lsda_len: 1 }], lsdas: vec![node(i + 1)] };
    let (first, second) = if reverse { (3, 2) } else { (2, 3) };
    ArmedFdes { groups: vec![edge(first), edge(second)], start_stop: false }
}

// Only the section count and the COMDAT membership matter after resolution.
fn file<'a>(storage: &'a LinkStorage, sections: &'a [Shdr], comdat_groups: &'a [ComdatGroup<'a>]) -> ObjectFile<'a> {
    ObjectFile {
        name: "gc.o",
        storage,
        sections,
        data: &[],
        cache_record: None,
        e_machine: 62,
        elf32: false,
        big_endian: false,
        e_flags: 0,
        origin: Default::default(),
        name_flags: Default::default(),
        section_features: Default::default(),
        common_storage: None,
        has_deplibs: false,
        attributes_section: None,
        shstrtab: &[],
        symbols: &[],
        strtab: &[],
        shndx_ext: &[],
        first_global: 0,
        relas: RelaTables::empty(),
        local_frames: None,
        lazy_relas: &[],
        alloc_rela_count: 0,
        comdat_groups,
        comdat_order: &[],
        comdat_offsets: &[0; NAME_SHARDS + 1],
        comdat_bytes: &[],
        gsym_meta: &[],
        sec_name_lens: &[],
        sec_class: &[],
        copied_bytes: 0,
        section_sizes: Default::default(),
        merge_bytes: 0,
        versioned_globals: false,
        symbol_features: Default::default(),
        has_merge_symbol: false,
        may_have_link_order: false,
        unknown_alloc_type: false,
        nonalloc_relocations: false,
        link_order_sections: &[],
        version_codes: &[],
        place_hints: &[],
        decompressed: None,
    }
}

/// Chains of conditional edges, `__start_` markers with many referrers and
/// hits on both, against the closure found by repeated scans.
#[test]
fn long_conditional_chains_match_a_plain_closure() {
    let storage = LinkStorage::new();
    for (seed, count) in (0..60usize).map(|seed| (seed, 100)).chain([(1, 40_000)]) {
        let mut state = seed as u64 * 2 + 1;
        let mut random = |bound: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as usize % bound
        };
        let sections = vec![<Shdr as bytemuck::Zeroable>::zeroed(); count + 1];
        let object = file(&storage, &sections, &[]);
        let files = [&object];
        // An ordinary edge from about one section in four.
        let (mut edges, mut offsets, mut plain) = (Vec::new(), vec![0, 0], Vec::new());
        for from in 1..=count {
            if random(4) == 0 {
                let to = 1 + random(count);
                edges.push(GcEdge::local(SectionId::from_usize_unchecked(to)));
                plain.push((from, to));
            }
            offsets.push(edges.len() as u32);
        }
        let pre = GcPre {
            per_file: vec![GcFileEdges::validated(&edges, &offsets, count + 1).unwrap()],
            referenced: vec![],
            rank: vec![],
            fdes: vec![],
            fde_groups: vec![],
            pinned: vec![],
            personalities: vec![],
            collectable: vec![],
        };
        // Each section keeps the next, listed last to first in two groups.
        let section = |at: usize| node(at as u32);
        let mut groups: Vec<_> =
            (0..1 + seed % 2).map(|_| ArmedFdeGroup { fdes: Vec::new(), lsdas: Vec::new() }).collect();
        for from in (1..count).rev().filter(|from| from % 97 != seed) {
            let group = &mut groups[from % (1 + seed % 2)];
            group.fdes.push(Fde { func: section(from), lsda_start: group.lsdas.len() as u32, lsda_len: 1 });
            group.lsdas.push(section(from + 1));
            plain.push((from, from + 1));
        }
        // Markers, one of them selecting nothing.
        let mut marker = ArmedFdeGroup { fdes: Vec::new(), lsdas: Vec::new() };
        for size in [2, 0, 3] {
            let start = marker.lsdas.len();
            marker.lsdas.extend((0..size).map(|_| section(1 + random(count))));
            for _ in 0..5 {
                let from = 1 + random(count);
                marker.fdes.push(Fde { func: section(from), lsda_start: start as u32, lsda_len: size as u32 });
                plain.extend(marker.lsdas[start..].iter().map(|to| (from, to.section().index())));
            }
        }
        groups.push(marker);
        let fdes = ArmedFdes { groups, start_stop: true };
        let root = 1 + random(count / 2);
        let mut expected = vec![false; count + 1];
        let mut next: Vec<Vec<usize>> = vec![Vec::new(); count + 1];
        plain.iter().for_each(|&(from, to)| next[from].push(to));
        let mut queue = vec![root];
        while let Some(at) = queue.pop() {
            if !std::mem::replace(&mut expected[at], true) {
                queue.extend(&next[at]);
            }
        }
        let live = Live::recording(&files, false);
        assert!(live.mark_root(section(root)));
        let (tables, rings) = ([&[][..]], [group_ring(&files[0])]);
        let graph = MarkGraph::new(&pre, &tables, &rings, &files);
        bald_test_support_par::par(|par| {
            let mut queue = vec![section(root)];
            drain_pre(par, graph, &live, &mut queue);
            fde_fixpoint(par, graph, &live, &fdes);
            assert!(queue.is_empty());
        });
        assert!((1..=count).all(|at| live.get(section(at)) == expected[at]), "seed {seed}");
    }
}
