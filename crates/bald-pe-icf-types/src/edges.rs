//! The candidates that each candidate refers to.

/// The nodes each node refers to, in order, in blocks of nodes.
pub struct Edges(Vec<Block>);

/// Those of the nodes of a block.
#[derive(Default)]
pub struct Block {
    /// Where each node's edges end.
    ends: Vec<u32>,
    nodes: Vec<u32>,
}

impl Block {
    /// Add an edge of the next node.
    #[inline]
    pub fn push(&mut self, node: u32) {
        self.nodes.push(node);
    }
    /// The next node has no more.
    #[inline]
    pub fn end(&mut self) {
        self.ends.push(u32::try_from(self.nodes.len()).expect("too many PE ICF relocations"));
    }
}

impl Edges {
    /// Nodes to a block; the last may have fewer.
    pub const NODES: usize = 1024;

    pub fn new(blocks: Vec<Block>) -> Self {
        assert!(blocks.split_last().is_none_or(|(_, whole)| whole.iter().all(|block| block.ends.len() == Self::NODES)));
        Self(blocks)
    }
    #[inline]
    pub fn of(&self, node: usize) -> &[u32] {
        let (block, at) = (&self.0[node / Self::NODES], node % Self::NODES);
        let start = if at == 0 { 0 } else { block.ends[at - 1] as usize };
        &block.nodes[start..block.ends[at] as usize]
    }
}

#[test]
fn edges_keep_their_nodes_across_blocks() {
    for count in [0, 1, 1023, 1024, 1025, 5000] {
        let of = |node: usize| (0..node % 4).map(move |at| (node * 7 + at) as u32);
        let nodes: Vec<usize> = (0..count).collect();
        let block = |nodes: &[usize]| {
            let mut block = Block::default();
            for &node in nodes {
                of(node).for_each(|to| block.push(to));
                block.end();
            }
            block
        };
        let edges = Edges::new(nodes.chunks(Edges::NODES).map(block).collect());
        for node in nodes {
            assert!(edges.of(node).iter().copied().eq(of(node)), "{node} of {count}");
        }
    }
}
