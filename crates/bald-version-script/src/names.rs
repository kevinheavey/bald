//! Which nodes a lookup has to visit, so that a script of many versions is
//! not read in full for every symbol.
use crate::VersionNode;
use bald_version_wildcards::{Wildcards, nodes::NodeWildcards};
use bstr::{BString, ByteSlice};
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// Nodes before an index beats comparing their names in order.
const INDEXED: usize = 32;

#[derive(Debug, Clone, Default)]
pub struct NodeIndex {
    /// The first node of each name. Empty for a short script, which `named` scans.
    names: Arc<FxHashMap<BString, usize>>,
    /// The nodes with a wildcard pattern, in order.
    pub wildcards: NodeWildcards,
}

impl NodeIndex {
    pub fn build(nodes: &[VersionNode]) -> Self {
        let mut names = FxHashMap::default();
        if nodes.len() > INDEXED {
            for (index, node) in nodes.iter().enumerate() {
                if let Some(name) = &node.name {
                    names.entry(name.clone()).or_insert(index);
                }
            }
        }
        let wildcards = (0..nodes.len()).filter(|&index| !nodes[index].filters.iter().all(Wildcards::is_empty));
        Self { names: Arc::new(names), wildcards: NodeWildcards::new(wildcards) }
    }

    #[inline]
    pub fn named(&self, nodes: &[VersionNode], name: &[u8]) -> Option<usize> {
        if nodes.len() > INDEXED {
            return self.names.get(name.as_bstr()).copied();
        }
        nodes.iter().position(|node| node.name.as_deref().is_some_and(|own| own == name))
    }
}
