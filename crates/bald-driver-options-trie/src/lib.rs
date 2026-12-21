//! The byte trie the linker option tables are walked with: one node per
//! prefix, a mask per vocabulary of names that end, join or take '=' there.

pub mod sorted;

// Parent slot + 1, child base, exact mask, joined mask, Separate '=' mask, operands.
pub type Node = (u16, u16, u8, u8, u8, u8);

#[inline]
pub fn transition(nodes: &[Node], index: usize, node: Node, byte: u8, coff: bool) -> Option<(usize, Node)> {
    let byte = if coff { byte.to_ascii_lowercase() } else { byte };
    let next = usize::from(node.1) + usize::from(byte);
    let child = *nodes.get(next)?;
    (usize::from(child.0) == index + 1).then_some((next, child))
}

pub fn exact(nodes: &[Node], bytes: impl Iterator<Item = u8>, coff: bool) -> Option<(usize, u8)> {
    let (mut index, mut node) = (0, nodes[0]);
    for byte in bytes {
        (index, node) = transition(nodes, index, node, byte, coff)?;
    }
    (node.2 != 0).then_some((node.5 as usize, node.2))
}

/// Match each participating vocabulary in one byte walk. A longer joined
/// prefix supersedes a shorter one; a complete exact name supersedes both.
pub fn lookup(nodes: &[Node], arg: &str, coff: bool) -> (u8, u8) {
    let (mut index, mut node) = (0, nodes[0]);
    let (mut matched, mut short) = (0, 0);
    let long_equals = arg.starts_with("--");
    for (depth, byte) in arg.bytes().enumerate() {
        if node.3 != 0 {
            matched |= node.3;
            if depth == 2 && arg.len() > 2 {
                short |= node.3;
            } else {
                short &= !node.3;
            }
        }
        if long_equals && byte == b'=' {
            matched |= node.4;
            short &= !node.4;
        }
        let Some((next, child)) = transition(nodes, index, node, byte, coff) else {
            return (matched, short);
        };
        index = next;
        node = child;
    }
    (matched | node.2, short & !node.2)
}

// Extension and GNU spelling rules take at most one separate value. Driver
// table entries can take more (for example, Mach-O's -sectcreate takes three).
pub const fn table_max(nodes: &[Node]) -> usize {
    let mut max = 1;
    let mut i = 0;
    while i < nodes.len() {
        if nodes[i].5 as usize > max {
            max = nodes[i].5 as usize;
        }
        i += 1;
    }
    max
}

#[cfg(kani)]
mod proofs;
