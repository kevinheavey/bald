use bald_pe_icf_types::folds::Folds;
use bald_pe_icf_types::{Node, Target};
use bald_pe_write_types::InputSectionRef;
use rayon::prelude::*;
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering};
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the candidates' refinement inputs")]
pub fn fold_reusing(
    par: &bald_par::Par,
    (nodes, children): (&[Node], &[(u32, Target<'_>)]),
    targets: &[Target<'_>],
    classes: Vec<u32>,
    uniform_alignment: bool,
    alignment: impl Fn(InputSectionRef) -> u64 + Sync,
    phase: &mut dyn FnMut(&str),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Folds {
    let children = |node: usize| {
        let range = &nodes[node].children;
        children[range.start as usize..range.end as usize].iter().map(|(_, child)| child)
    };
    let all = |node: usize| targets[nodes[node].targets.clone()].iter().chain(children(node));
    // Every round compares these again, in 24 bytes a target. Compared once
    // here, they leave the rounds only the candidates, in four.
    let mut classes = classes;
    bald_icf_partition::split_classes(
        par,
        &mut classes,
        |i, classes| {
            let mut h = FxHasher::default();
            classes[i].hash(&mut h);
            nodes[i].children.len().hash(&mut h);
            for target in all(i) {
                target.fixed().hash(&mut h);
            }
            h.finish()
        },
        |a, b, _| {
            nodes[a].targets.len() == nodes[b].targets.len()
                && nodes[a].children.len() == nodes[b].children.len()
                && all(a).map(|target| target.fixed()).eq(all(b).map(|target| target.fixed()))
        },
    );
    let edges = Edges::new(par, nodes.len(), |node| {
        all(node).filter_map(|target| match target {
            Target::Candidate(node, _) => Some(*node),
            Target::Section(..) | Target::Absolute(_) | Target::Name(_) => None,
        })
    });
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

/// The candidates each node names, in order, in blocks of nodes.
struct Edges(Vec<Block>);
struct Block {
    /// Where each node's edges end.
    ends: Vec<u32>,
    nodes: Vec<u32>,
}
impl Edges {
    const NODES: usize = 1024;
    fn new<I: Iterator<Item = u32>>(par: &bald_par::Par, count: usize, of: impl Fn(usize) -> I + Sync) -> Self {
        let block = |block: usize| {
            let first = block * Self::NODES;
            let mut nodes = Vec::new();
            let ends = (first..count.min(first + Self::NODES))
                .map(|node| {
                    nodes.extend(of(node));
                    u32::try_from(nodes.len()).expect("too many PE ICF relocations")
                })
                .collect();
            Block { ends, nodes }
        };
        Self(par.into_iter(0..count.div_ceil(Self::NODES)).map(block).collect())
    }
    #[inline]
    fn of(&self, node: usize) -> &[u32] {
        let (block, at) = (&self.0[node / Self::NODES], node % Self::NODES);
        let start = if at == 0 { 0 } else { block.ends[at - 1] as usize };
        &block.nodes[start..block.ends[at] as usize]
    }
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
    let classes = &*classes;
    par.iter(nodes)
        .enumerate()
        .filter_map(|(i, node)| {
            let representative = nodes[classes[i] as usize].input;
            (node.input != representative).then_some((node.input, representative))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::Edges;

    #[test]
    fn edges_keep_their_nodes_across_blocks() {
        bald_test_support_par::par(|par| {
            for count in [0, 1, 1023, 1024, 1025, 5000] {
                let of = |node: usize| (0..node % 4).map(move |at| (node * 7 + at) as u32);
                let edges = Edges::new(par, count, of);
                for node in 0..count {
                    assert!(edges.of(node).iter().copied().eq(of(node)), "{node} of {count}");
                }
            }
        });
    }
}
