//! Which of a script's version nodes have a wildcard that matches a name.
use crate::{Wildcards, rules::Rules};
use bald_symbol_pattern::Pattern;
use std::sync::Arc;

/// A node's `global:` and `local:` lists, then those of its C++ names.
pub type Lists<'a> = [(&'a [Pattern], &'a Wildcards); 4];

/// Up to this many nodes are as quickly asked one by one.
const FEW: usize = 32;

#[derive(Clone, Debug, Default)]
pub struct NodeWildcards {
    /// The nodes with a wildcard pattern, in order.
    nodes: Arc<[usize]>,
    /// The wildcards of many nodes, by list, once a name needs them.
    lists: bald_par::Once<Arc<[AllNodes; 4]>>,
}

/// The wildcards that all nodes have in one of their lists.
#[derive(Debug)]
struct AllNodes {
    wildcards: Rules,
    /// The node of each.
    nodes: Vec<usize>,
    /// The last node with a bare `*`.
    star: Option<usize>,
}

impl AllNodes {
    /// The patterns with their nodes, the nodes that win over others last.
    fn new<'a>(patterns: impl Iterator<Item = (usize, &'a Pattern)>) -> Self {
        let (mut nodes, mut wildcards, mut star) = (Vec::new(), Vec::new(), None);
        for (node, pattern) in patterns.filter(|(_, pattern)| pattern.is_wildcard()) {
            if matches!(pattern, Pattern::Any) {
                star = Some(node);
            } else {
                nodes.push(node);
                wildcards.push(pattern);
            }
        }
        Self { wildcards: Rules::last(wildcards), nodes, star }
    }

    fn find(&self, name: &[u8]) -> Option<usize> {
        self.wildcards.find(name).map(|at| self.nodes[at])
    }
}

impl NodeWildcards {
    pub fn new(nodes: impl Iterator<Item = usize>) -> Self {
        Self { nodes: nodes.collect(), lists: Default::default() }
    }

    /// For the `global:` and then the `local:` lists, the last node by `rank`
    /// with a wildcard that matches the name, and the last with a bare `*`.
    /// `lists` and `rank` must give the same answers at every call.
    pub fn winners<'a>(
        &self,
        lists: impl Fn(usize) -> Lists<'a> + Sync,
        rank: impl Fn(usize) -> usize + Sync,
        name: &[u8],
        demangled: Option<&[u8]>,
        accelerate: bool,
    ) -> [[Option<usize>; 2]; 2] {
        let mut winners = [[None; 2]; 2];
        let later = |old: &mut Option<usize>, node: usize| {
            if old.is_none_or(|old| rank(node) >= rank(old)) {
                *old = Some(node);
            }
        };
        let names = [Some(name), Some(name), demangled, demangled];
        if self.nodes.len() > FEW {
            let all = self.lists.get_or_init(|| {
                let mut ranked = self.nodes.to_vec();
                ranked.sort_by_key(|&node| rank(node));
                let (ranked, lists) = (&ranked, &lists);
                let of = |list: usize| {
                    ranked.iter().flat_map(move |&node| lists(node)[list].0.iter().map(move |pattern| (node, pattern)))
                };
                Arc::new([0, 1, 2, 3].map(|list| AllNodes::new(of(list))))
            });
            for (at, (list, name)) in all.iter().zip(names).enumerate() {
                let Some(name) = name else { continue };
                let [specific, star] = &mut winners[at % 2];
                list.find(name).into_iter().for_each(|node| later(specific, node));
                list.star.into_iter().for_each(|node| later(star, node));
            }
            return winners;
        }
        for &node in self.nodes.iter() {
            for (at, ((patterns, filter), name)) in lists(node).into_iter().zip(names).enumerate() {
                let Some(name) = name else { continue };
                let (specific, star) = filter.matches(patterns, name, accelerate);
                if specific {
                    later(&mut winners[at % 2][0], node);
                }
                if star {
                    later(&mut winners[at % 2][1], node);
                }
            }
        }
        winners
    }
}
