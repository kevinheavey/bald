//! A patch's changes to a slotted export trie
//! (`bald_macho_dyld::encode_exports_slotted`), made where they are: the
//! nodes on the changed names' paths are written again after the trie, the
//! root in its slot, and every other node stays where it is. Encoding
//! rust-analyzer's 259,000 exports again for a few changed ones took 50 ms
//! of a patch; this takes what the changed paths take.

use bald_macho_dyld::EXPORT_ROOT_SLOT;

/// The trie's length when it was last encoded whole, and the length in use,
/// if `trie` is slotted: its root's first child offset takes five bytes,
/// which no smaller trie than 256 MiB needs, and the slot's last eight
/// bytes hold the lengths. What follows the length in use is the room a
/// link-edit stream keeps, zeros a splice can write over.
pub fn slotted(trie: &[u8]) -> Option<(usize, usize)> {
    let slot = trie.get(..EXPORT_ROOT_SLOT)?;
    let mut at = 0;
    let terminal = usize::try_from(uleb(slot, &mut at)?).ok()?;
    at = at.checked_add(terminal)?;
    if *slot.get(at)? == 0 {
        return None;
    }
    at += 1 + slot.get(at + 1..)?.iter().position(|&byte| byte == 0)? + 1;
    let start = at;
    uleb(slot, &mut at)?;
    let length = |at: usize| u32::from_le_bytes(slot[at..at + 4].try_into().unwrap_or_default()) as usize;
    let (encoded, used) = (length(EXPORT_ROOT_SLOT - 8), length(EXPORT_ROOT_SLOT - 4));
    (at - start == 5 && EXPORT_ROOT_SLOT <= encoded && encoded <= used && used <= trie.len()).then_some((encoded, used))
}

/// A name's new terminal (its flags and value, as a node holds them), or
/// `None` where it is no longer exported.
pub type Change<'a> = (&'a [u8], Option<&'a [u8]>);

/// `trie` with `changes` made, sorted by name and each name once; `None`
/// where it is not slotted or is malformed, where the root outgrows its
/// slot or a node 255 edges, or where what the trie no longer reaches would
/// pass its length when encoded whole: then encode it whole again.
pub fn splice(trie: &[u8], changes: &[Change<'_>]) -> Option<Vec<u8>> {
    let (encoded, used) = slotted(trie)?;
    let root = parse(trie, 0)?;
    let root = apply(trie, root, changes, 0)?.unwrap_or_default();
    let mut out = trie[..used].to_vec();
    let edges = place_children(root.edges, &mut out)?;
    let mut slot = Vec::with_capacity(EXPORT_ROOT_SLOT);
    write_node(&mut slot, root.terminal.as_deref(), &edges, true)?;
    // Padded as a whole trie is, to the pointer size.
    out.resize(out.len().next_multiple_of(8), 0);
    if slot.len() > EXPORT_ROOT_SLOT - 8 || out.len() > 2 * encoded {
        return None;
    }
    slot.resize(EXPORT_ROOT_SLOT - 8, 0);
    slot.extend_from_slice(&u32::try_from(encoded).ok()?.to_le_bytes());
    slot.extend_from_slice(&u32::try_from(out.len()).ok()?.to_le_bytes());
    out[..EXPORT_ROOT_SLOT].copy_from_slice(&slot);
    Some(out)
}

/// A terminal as a node holds it: its flags, then its value.
pub fn terminal(flags: u64, value: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(8);
    put_uleb(&mut out, flags, false);
    put_uleb(&mut out, value, false);
    out
}

/// A node's child: where the trie has it, or rewritten.
enum Child {
    Old(usize),
    New(Box<Node>),
}

#[derive(Default)]
struct Node {
    terminal: Option<Vec<u8>>,
    edges: Vec<(Vec<u8>, Child)>,
}

/// Names are a few hundred bytes; a path deeper than this is a cycle.
const DEPTH: usize = 4096;

/// `node` with `changes` (names relative to it) made: `Some(None)` where
/// nothing is left of it.
fn apply(trie: &[u8], mut node: Node, changes: &[Change<'_>], depth: usize) -> Option<Option<Node>> {
    if depth > DEPTH {
        return None;
    }
    let mut rest = changes;
    while let Some((&(name, terminal), tail)) = rest.split_first()
        && name.is_empty()
    {
        node.terminal = terminal.map(<[u8]>::to_vec);
        rest = tail;
    }
    while let Some(&(first, _)) = rest.first() {
        let byte = first[0];
        let end = rest.iter().position(|(name, _)| name[0] != byte).unwrap_or(rest.len());
        let (group, tail) = rest.split_at(end);
        rest = tail;
        let strip = |by: usize| -> Vec<Change<'_>> { group.iter().map(|&(name, t)| (&name[by..], t)).collect() };
        match node.edges.iter().position(|(label, _)| label[0] == byte) {
            Some(edge) => {
                let common = group.iter().map(|(name, _)| shared(&node.edges[edge].0, name)).min()?;
                let (label, child) = node.edges.remove(edge);
                let below = if common == label.len() {
                    match child {
                        Child::Old(at) => parse(trie, at)?,
                        Child::New(node) => *node,
                    }
                } else if group.iter().all(|(_, terminal)| terminal.is_none()) {
                    // Nothing below the split is exported to be removed.
                    node.edges.insert(edge, (label, child));
                    continue;
                } else {
                    Node { terminal: None, edges: vec![(label[common..].to_vec(), child)] }
                };
                if let Some(below) = apply(trie, below, &strip(common), depth + 1)? {
                    node.edges.insert(edge, (label[..common].to_vec(), Child::New(Box::new(below))));
                }
            }
            None => {
                let added: Vec<Change<'_>> = group.iter().copied().filter(|(_, t)| t.is_some()).collect();
                let Some(&(first, _)) = added.first() else { continue };
                let common = added.iter().map(|(name, _)| shared(first, name)).min()?;
                let added: Vec<Change<'_>> = added.iter().map(|&(name, t)| (&name[common..], t)).collect();
                if let Some(below) = apply(trie, Node::default(), &added, depth + 1)? {
                    let at = node.edges.partition_point(|(label, _)| label.as_slice() < &first[..common]);
                    node.edges.insert(at, (first[..common].to_vec(), Child::New(Box::new(below))));
                }
            }
        }
    }
    Some((node.terminal.is_some() || !node.edges.is_empty()).then_some(node))
}

/// Each new child written after `out`, children before their parents, so
/// that every offset a node holds is known when it is written.
fn place_children(edges: Vec<(Vec<u8>, Child)>, out: &mut Vec<u8>) -> Option<Vec<(Vec<u8>, usize)>> {
    let mut placed = Vec::with_capacity(edges.len());
    for (label, child) in edges {
        let at = match child {
            Child::Old(at) => at,
            Child::New(node) => {
                let edges = place_children(node.edges, out)?;
                let at = out.len();
                write_node(out, node.terminal.as_deref(), &edges, false)?;
                at
            }
        };
        placed.push((label, at));
    }
    Some(placed)
}

fn write_node(out: &mut Vec<u8>, terminal: Option<&[u8]>, edges: &[(Vec<u8>, usize)], padded: bool) -> Option<()> {
    let terminal = terminal.unwrap_or_default();
    put_uleb(out, terminal.len() as u64, false);
    out.extend_from_slice(terminal);
    out.push(u8::try_from(edges.len()).ok()?);
    for (label, at) in edges {
        out.extend_from_slice(label);
        out.push(0);
        put_uleb(out, *at as u64, padded);
    }
    Some(())
}

/// Padded, five bytes whatever the value, as a slotted root's offsets.
fn put_uleb(out: &mut Vec<u8>, mut value: u64, padded: bool) {
    for byte in 0.. {
        let low = (value & 0x7f) as u8;
        value >>= 7;
        let more = if padded { byte < 4 } else { value != 0 };
        out.push(if more { low | 0x80 } else { low });
        if !more {
            return;
        }
    }
}

fn uleb(bytes: &[u8], at: &mut usize) -> Option<u64> {
    bald_binary_read::leb128::read_uleb128(bytes, at).ok()
}

/// The node at `at`.
fn parse(trie: &[u8], at: usize) -> Option<Node> {
    let mut cursor = at;
    let size = usize::try_from(uleb(trie, &mut cursor)?).ok()?;
    let terminal = (size != 0).then(|| trie.get(cursor..cursor.checked_add(size)?)).map(Option::unwrap_or_default);
    cursor += size;
    let count = *trie.get(cursor)?;
    cursor += 1;
    let mut edges = Vec::with_capacity(count.into());
    for _ in 0..count {
        let end = trie.get(cursor..)?.iter().position(|&byte| byte == 0)?;
        let label = trie[cursor..cursor + end].to_vec();
        cursor += end + 1;
        let child = usize::try_from(uleb(trie, &mut cursor)?).ok()?;
        if label.is_empty() || child >= trie.len() {
            return None;
        }
        edges.push((label, Child::Old(child)));
    }
    Some(Node { terminal: terminal.filter(|t| !t.is_empty()).map(<[u8]>::to_vec), edges })
}

fn shared(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

#[cfg(test)]
mod tests;
