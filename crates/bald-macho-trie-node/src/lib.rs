//! The bytes of a node in a Mach-O export trie: what the name that ends
//! there is exported as, then the labels and positions of the nodes below.
//!
//! `positions` holds the position of each node. Every `put_` function writes at `at` and gives the position after it.

use bald_macho_types::{EXPORT_SYMBOL_FLAGS_REEXPORT, EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION};

/// What a name is exported as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terminal<'a> {
    pub flags: u64,
    /// An offset in the image, an absolute value or a library's number.
    pub value: u64,
    /// For a re-export, the name in that library, empty for the same name.
    pub reexport: Option<&'a [u8]>,
}

/// A node below: the label on the way there, and its index in the positions.
pub type Edge<'a> = (&'a [u8], usize);

/// The flags of an export of one of the `EXPORT_SYMBOL_FLAGS_KIND_` kinds.
pub fn export_flags(kind: u64, weak: bool, reexport: bool) -> u64 {
    let weak = if weak { EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION } else { 0 };
    let reexport = if reexport { EXPORT_SYMBOL_FLAGS_REEXPORT } else { 0 };
    kind | weak | reexport
}

pub fn uleb_size(value: u64) -> usize {
    ((64 - (value | 1).leading_zeros()) as usize).div_ceil(7)
}

fn terminal_size(terminal: Terminal<'_>) -> usize {
    let import = match terminal.reexport {
        Some(name) => name.len() + 1,
        None => 0,
    };
    uleb_size(terminal.flags) + uleb_size(terminal.value) + import
}

/// The size of a node without the positions of the nodes below.
pub fn fixed_size(terminal: Option<Terminal<'_>>, edges: &[Edge<'_>]) -> usize {
    let size = match terminal {
        Some(terminal) => terminal_size(terminal),
        None => 0,
    };
    uleb_size(size as u64) + size + labels_size(edges)
}

/// The count of the nodes below, and their labels.
fn labels_size(edges: &[Edge<'_>]) -> usize {
    let mut size = 1;
    for (label, _) in edges {
        size += label.len() + 1;
    }
    size
}

fn positions_size(edges: &[Edge<'_>], positions: &[usize]) -> usize {
    let mut size = 0;
    for &(_, below) in edges {
        size += uleb_size(positions[below] as u64);
    }
    size
}

fn put_uleb(out: &mut [u8], mut at: usize, mut value: u64) -> usize {
    while value >= 0x80 {
        out[at] = value as u8 | 0x80;
        at += 1;
        value >>= 7;
    }
    out[at] = value as u8;
    at + 1
}

/// A number below 2^35 in five bytes, however small it is.
fn put_wide(out: &mut [u8], at: usize, value: u64) -> usize {
    out[at] = value as u8 | 0x80;
    out[at + 1] = (value >> 7) as u8 | 0x80;
    out[at + 2] = (value >> 14) as u8 | 0x80;
    out[at + 3] = (value >> 21) as u8 | 0x80;
    out[at + 4] = (value >> 28) as u8;
    at + 5
}

fn put_bytes(out: &mut [u8], at: usize, bytes: &[u8]) -> usize {
    let end = at + bytes.len();
    out[at..end].copy_from_slice(bytes);
    end
}

/// Up to 255 nodes below. `wide` gives each position five bytes.
fn put_edges(out: &mut [u8], at: usize, edges: &[Edge<'_>], positions: &[usize], wide: bool) -> usize {
    out[at] = edges.len() as u8;
    let mut at = at + 1;
    for &(label, below) in edges {
        at = put_bytes(out, at, label);
        out[at] = 0;
        let position = positions[below];
        at = if wide { put_wide(out, at + 1, position as u64) } else { put_uleb(out, at + 1, position as u64) };
    }
    at
}

pub fn put_node(
    out: &mut [u8],
    at: usize,
    terminal: Option<Terminal<'_>>,
    edges: &[Edge<'_>],
    positions: &[usize],
    wide: bool,
) -> usize {
    let Some(terminal) = terminal else { return put_encoded(out, at, &[], edges, positions, wide) };
    let at = put_uleb(out, at, terminal_size(terminal) as u64);
    let at = put_uleb(out, at, terminal.flags);
    let mut at = put_uleb(out, at, terminal.value);
    if let Some(name) = terminal.reexport {
        at = put_bytes(out, at, name);
        out[at] = 0;
        at += 1;
    }
    put_edges(out, at, edges, positions, wide)
}

/// A node whose terminal is already in bytes, or empty if it has none.
fn put_encoded(
    out: &mut [u8],
    at: usize,
    terminal: &[u8],
    edges: &[Edge<'_>],
    positions: &[usize],
    wide: bool,
) -> usize {
    let at = put_uleb(out, at, terminal.len() as u64);
    let at = put_bytes(out, at, terminal);
    put_edges(out, at, edges, positions, wide)
}

/// The terminal of an export from this image, in bytes.
pub fn terminal_bytes(flags: u64, value: u64) -> Vec<u8> {
    let mut out = vec![0; uleb_size(flags) + uleb_size(value)];
    let at = put_uleb(&mut out, 0, flags);
    put_uleb(&mut out, at, value);
    out
}

/// Append a node like `put_encoded`, unless it has too many nodes below.
pub fn append_node(out: &mut Vec<u8>, terminal: &[u8], edges: &[Edge<'_>], positions: &[usize], wide: bool) -> bool {
    if edges.len() > 255 {
        return false;
    }
    let below = if wide { 5 * edges.len() } else { positions_size(edges, positions) };
    let size = uleb_size(terminal.len() as u64) + terminal.len() + labels_size(edges) + below;
    let at = out.len();
    out.resize(at + size, 0);
    put_encoded(out, at, terminal, edges, positions, wide);
    true
}

/// A node of a trie under construction.
#[derive(Default)]
pub struct Node<'a> {
    pub terminal: Option<Terminal<'a>>,
    pub edges: Vec<Edge<'a>>,
}

fn node_size(nodes: &[Node<'_>], i: usize, positions: &[usize]) -> usize {
    let node = &nodes[i];
    fixed_size(node.terminal, &node.edges) + positions_size(&node.edges, positions)
}

/// Place the nodes that `order` lists from `start` on, and give the end.
/// Each node comes after the nodes below it, so its size is known.
pub fn lay_out(nodes: &[Node<'_>], order: &[usize], positions: &mut [usize], start: usize) -> usize {
    let mut end = start;
    for &i in order {
        positions[i] = end;
        end += node_size(nodes, i, positions);
    }
    end
}

fn put_one(out: &mut [u8], at: usize, nodes: &[Node<'_>], i: usize, positions: &[usize]) -> usize {
    let node = &nodes[i];
    put_node(out, at, node.terminal, &node.edges, positions, false)
}

/// Write the nodes that `run` lists one after another.
pub fn put_nodes(out: &mut [u8], nodes: &[Node<'_>], run: &[usize], positions: &[usize]) -> usize {
    let mut at = 0;
    for &i in run {
        at = put_one(out, at, nodes, i, positions);
    }
    at
}
