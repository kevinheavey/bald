//! Persistent monotone reachability, including deletion of edges and cycles.
//! Recompute the downstream cone in the union of the previous/current graph.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_relink_reuse::{Key, PlanPhase, Session};
use rustc_hash::{FxHashMap, FxHashSet};
use twox_hash::XxHash3_128;
mod codec;
pub type Id = [u8; 16];
#[cfg_attr(test, derive(serde::Serialize, serde::Deserialize))]
struct Node {
    id: Id,
    edges: Vec<Id>,
    root: bool,
    live: bool,
}
pub struct Result {
    pub live: Vec<bool>,
    pub reused: usize,
}
fn identity_key(origin: &[u8]) -> [u8; 32] {
    // Preserve Key::bytes(origin) followed by Key::word(index), without growing
    // a heap buffer for this fixed-size persistent identity encoding.
    let mut key = [0; 32];
    Le::put_at(&mut key, 0, origin.len() as u64);
    key[8..24].copy_from_slice(&XxHash3_128::oneshot(origin).to_le_bytes());
    key
}
pub fn identity(origin: &[u8], index: usize) -> Id {
    let mut key = identity_key(origin);
    key[24..].copy_from_slice(&(index as u64).to_le_bytes());
    XxHash3_128::oneshot(&key).to_le_bytes()
}
/// Append consecutive node identities, hashing their shared origin once.
/// Preserve the single-node encoding and avoid batch setup for tiny rows.
pub fn append_identities(ids: &mut Vec<Id>, origin: &[u8], count: usize) {
    if count == 0 {
        return;
    }
    let mut key = identity_key(origin);
    if count == 1 {
        ids.push(XxHash3_128::oneshot(&key).to_le_bytes());
        return;
    }
    ids.extend((0..count).map(|index| {
        key[24..].copy_from_slice(&(index as u64).to_le_bytes());
        XxHash3_128::oneshot(&key).to_le_bytes()
    }));
}
/// Flatten object sections and return each object's starting node offset.
pub fn section_identities<'a>(objects: impl IntoIterator<Item = (&'a [u8], usize)>) -> (Vec<Id>, Vec<usize>) {
    let mut ids = Vec::new();
    let mut starts = vec![0];
    for (name, sections) in objects {
        append_identities(&mut ids, name, sections);
        starts.push(ids.len());
    }
    (ids, starts)
}
pub fn solve(session: Option<&Session>, ids: &[Id], edges: &[Vec<usize>], roots: &[bool]) -> Result {
    let phase = PlanPhase::PeGcNodes;
    assert_eq!(ids.len(), edges.len());
    assert_eq!(ids.len(), roots.len());
    let indices: FxHashSet<_> = ids.iter().copied().collect();
    // Duplicate identities must never inherit an unrelated node's state.
    let unique = indices.len() == ids.len();
    let mut key = Key::default();
    key.bytes(b"incremental-graph");
    key.bytes(phase.name().as_bytes());
    let key = key.finish();
    let previous =
        session.filter(|_| unique).and_then(|s| s.probe(key)).and_then(|b| codec::decode(&b)).unwrap_or_default();
    let (nodes, reused) = update_indexed(&previous, ids, edges, roots, &indices);
    let live = nodes.iter().map(|n| n.live).collect();
    if let Some(session) = session.filter(|_| unique)
        && let Some(bytes) = codec::encode(&nodes)
    {
        // Tiny headers need less space as a slice than as a Vec descriptor.
        // Larger snapshots keep the encoder's buffer instead of copying it.
        if bytes.len() <= std::mem::size_of::<Vec<u8>>() {
            session.record(key, &bytes);
        } else {
            session.record_owned(key, bytes);
        }
    }
    if let Some(session) = session {
        session.account_plans(phase, reused, nodes.len() - reused);
    }
    Result { live, reused }
}
#[cfg(test)]
mod tests;

#[cfg(test)]
fn update(previous: &[Node], ids: &[Id], edges: &[Vec<usize>], roots: &[bool]) -> (Vec<Node>, usize) {
    let indices = ids.iter().copied().collect();
    update_indexed(previous, ids, edges, roots, &indices)
}

// The four-vertex proof uses the same update with bounded ID tables.
include!("update.rs");

#[cfg(any(test, kani))]
mod proofs;
