use bald_pe_icf_types::{Node, Target};
use bald_pe_write_types::InputSectionRef;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHasher};
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering};
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the candidates' refinement inputs")]
pub fn fold_reusing(
    par: &bald_par::Par,
    nodes: &[Node<'_>],
    targets: &[Target<'_>],
    classes: Vec<u32>,
    uniform_alignment: bool,
    alignment: impl Fn(InputSectionRef) -> u64 + Sync,
    phase: &mut dyn FnMut(&str),
    reuse: Option<&bald_relink_reuse::Session>,
) -> FxHashMap<InputSectionRef, InputSectionRef> {
    let mut classes = bald_icf_partition::retained::refine_pe_components(
        par,
        classes,
        |i| {
            targets[nodes[i].targets.clone()].iter().chain(&nodes[i].children).filter_map(|target| match target {
                Target::Candidate(node, _) => Some(*node as usize),
                Target::Section(..) | Target::Absolute(_) | Target::Name(_) => None,
            })
        },
        |i, classes| {
            let mut h = FxHasher::default();
            classes[i].hash(&mut h);
            for target in &targets[nodes[i].targets.clone()] {
                target.refined(classes).hash(&mut h);
            }
            nodes[i].children.len().hash(&mut h);
            for child in &nodes[i].children {
                child.refined(classes).hash(&mut h);
            }
            h.finish()
        },
        |a, b, classes| {
            classes[a] == classes[b]
                && targets[nodes[a].targets.clone()]
                    .iter()
                    .map(|t| t.refined(classes))
                    .eq(targets[nodes[b].targets.clone()].iter().map(|t| t.refined(classes)))
                && nodes[a]
                    .children
                    .iter()
                    .map(|t| t.refined(classes))
                    .eq(nodes[b].children.iter().map(|t| t.refined(classes)))
        },
        reuse,
    );
    phase("pe-icf-refine");
    let folded = folded(par, nodes, &mut classes, uniform_alignment, alignment);
    let mut folds = FxHashMap::with_capacity_and_hasher(folded.len(), Default::default());
    folds.extend(folded);
    folds
}

/// Each folded node's input and the input it folds into.
fn folded(
    par: &bald_par::Par,
    nodes: &[Node<'_>],
    classes: &mut [u32],
    uniform_alignment: bool,
    alignment: impl Fn(InputSectionRef) -> u64 + Sync,
) -> Vec<(InputSectionRef, InputSectionRef)> {
    // A class can fold across alignment requirements. Emit the member with
    // the strongest requirement so placement preserves every member's ABI.
    // Uniform inputs keep the original single-pass folding path and allocate
    // no alignment map. Most compiler-produced code has uniform alignment.
    if !uniform_alignment {
        // The representative is the class's first member of the largest
        // alignment: the largest (alignment, inverted index) per class, found
        // in parallel (serially, 6 ms of O3DE's 1.1 million nodes).
        let best: Vec<AtomicU64> = par.into_iter(0..nodes.len()).map(|_| AtomicU64::new(0)).collect();
        par.iter(nodes).zip(&*classes).enumerate().for_each(|(i, (node, &class))| {
            let alignment = u64::from(u32::try_from(alignment(node.input)).unwrap_or(u32::MAX));
            best[class as usize].fetch_max(alignment << 32 | u64::from(!(i as u32)), Ordering::Relaxed);
        });
        par.iter_mut(&mut *classes).for_each(|class| *class = !(best[*class as usize].load(Ordering::Relaxed) as u32));
    }
    // Found in parallel and inserted into a table sized once: a large link
    // folds hundreds of thousands (Chromium's took 126 ms serially).
    let classes = &*classes;
    par.iter(nodes)
        .enumerate()
        .filter_map(|(i, node)| {
            let representative = nodes[classes[i] as usize].input;
            (node.input != representative).then_some((node.input, representative))
        })
        .collect()
}
