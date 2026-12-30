use bald_pe_icf_types::Node;
use bald_pe_icf_types::edges::Edges;
use bald_pe_icf_types::folds::Folds;
use bald_pe_write_types::InputSectionRef;
use rayon::prelude::*;
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering};
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the candidates' refinement inputs")]
pub fn fold_reusing(
    par: &bald_par::Par,
    nodes: &[Node],
    digests: &[u128],
    edges: &Edges,
    mut classes: Vec<u32>,
    uniform_alignment: bool,
    alignment: impl Fn(InputSectionRef) -> u64 + Sync,
    phase: &mut dyn FnMut(&str),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Folds {
    // What does not change between rounds is compared once.
    bald_icf_partition::split_classes(
        par,
        &mut classes,
        |i, classes| {
            let mut h = FxHasher::default();
            classes[i].hash(&mut h);
            digests[i].hash(&mut h);
            h.finish()
        },
        |a, b, _| digests[a] == digests[b],
    );
    let mut classes = bald_icf_partition::retained::refine_pe_components(
        par,
        classes,
        |i| edges.of(i).iter().map(|&node| node as usize),
        |i, classes| {
            let mut h = FxHasher::default();
            h.write_u32(classes[i]);
            for &node in edges.of(i) {
                h.write_u32(classes[node as usize]);
            }
            h.finish()
        },
        // Members of a class have as many edges, by the comparison above.
        |a, b, classes| {
            classes[a] == classes[b]
                && edges.of(a).iter().zip(edges.of(b)).all(|(&a, &b)| classes[a as usize] == classes[b as usize])
        },
        reuse,
    );
    phase("pe-icf-refine");
    Folds::new(folded(par, nodes, &mut classes, uniform_alignment, alignment))
}

/// Each folded node's input and the input it folds into.
fn folded(
    par: &bald_par::Par,
    nodes: &[Node],
    classes: &mut [u32],
    uniform_alignment: bool,
    alignment: impl Fn(InputSectionRef) -> u64 + Sync,
) -> Vec<(InputSectionRef, InputSectionRef)> {
    // A class can fold across alignment requirements. Emit the member with
    // the strongest requirement so placement preserves every member's ABI.
    // Uniform inputs keep the original single-pass folding path and allocate
    // no alignment map. Most compiler-produced code has uniform alignment.
    if !uniform_alignment {
        let best = strongest(par, classes, |i| alignment(nodes[i].input));
        represent(par, classes, &best);
    }
    rows(par, nodes, classes)
}

/// The member that represents each class, its first of the largest alignment:
/// the largest (alignment, inverted index), found in parallel (serially, 6 ms
/// of O3DE's 1.1 million nodes). Zero for a class of one, and where no class
/// is named.
fn strongest(par: &bald_par::Par, classes: &[u32], alignment: impl Fn(usize) -> u64 + Sync) -> Vec<AtomicU64> {
    let best: Vec<AtomicU64> = par.into_iter(0..classes.len()).map(|_| AtomicU64::new(0)).collect();
    let offer = |class: u32, i: usize| {
        let alignment = u64::from(u32::try_from(alignment(i)).unwrap_or(u32::MAX));
        best[class as usize].fetch_max(alignment << 32 | u64::from(!(i as u32)), Ordering::Relaxed);
    };
    // A class of one, which most are, needs no look at its section. The
    // first other member offers the one that names the class.
    par.iter(classes).enumerate().filter(|&(i, &class)| class as usize != i).for_each(|(i, &class)| {
        if best[class as usize].load(Ordering::Relaxed) == 0 {
            offer(class, class as usize);
        }
        offer(class, i);
    });
    best
}

/// Names each class by the member that `strongest` found.
fn represent(par: &bald_par::Par, classes: &mut [u32], best: &[AtomicU64]) {
    par.iter_mut(classes).for_each(|class| match best[*class as usize].load(Ordering::Relaxed) {
        0 => {}
        best => *class = !(best as u32),
    });
}

/// Each node that isn't the one that names its class, and that one.
fn rows(par: &bald_par::Par, nodes: &[Node], classes: &[u32]) -> Vec<(InputSectionRef, InputSectionRef)> {
    par.iter(nodes)
        .enumerate()
        .filter_map(|(i, node)| {
            let representative = nodes[classes[i] as usize].input;
            (node.input != representative).then_some((node.input, representative))
        })
        .collect()
}
