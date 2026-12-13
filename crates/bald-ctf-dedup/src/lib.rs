//! Exact equivalence of ordered, labeled CTF type graphs, including cycles.
//!
//! Local shapes seed the partition. A block is then a splitter for every
//! reference slot: predecessors pointing into it must form entire equivalence
//! classes. Only the smaller half of a split is scheduled unless the old block
//! was already pending. Thus each reverse edge is visited O(log N) times, rather
//! than rescanning the graph once per level of a deeply nested type.
#![forbid(unsafe_code)]

mod dag;

pub mod bindings;
use std::collections::{HashMap, VecDeque};
use std::hash::{BuildHasher, RandomState};

use anyhow::{Result, bail, ensure};
use bald_ctf_types::{CHILD_BIT, Graph, Kind, Limits, Partition, Type, TypeId};

/// Partition types by their complete recursive structure. Type names, member
/// order and offsets, encodings, and qualifiers all participate. Root visibility
/// does not; the caller merges it after choosing representatives. Forwards are
/// ordinary distinct shapes here: resolving them belongs to dictionary merging.
///
/// References are global, one-based IDs; zero denotes void. The returned node
/// indices and class indices are zero-based and deterministic in input order.
pub fn partition(graph: &Graph, limits: Limits) -> Result<Partition> {
    partition_with_hasher(graph, limits, RandomState::new()).map(|(part, _)| part)
}

/// A graph and its local-shape classes for a reference-only rewrite.
/// Refinement consumes the recording and cannot be redirected to another graph.
///
/// ```compile_fail,E0061
/// use bald_ctf_dedup::Recording;
/// use bald_ctf_types::{Graph, Limits};
/// fn exchange(recording: Recording<'_>, other: &Graph) {
///     let _ = recording.refine(other, Limits::default());
/// }
/// ```
pub struct Recording<'a> {
    graph: &'a mut Graph,
    classes: Vec<usize>,
    count: usize,
    forwards: HashMap<(u8, Vec<u8>), TypeId>,
}

impl Recording<'_> {
    pub fn graph(&self) -> &Graph {
        self.graph
    }

    pub fn same_local_shape(&self, a: usize, b: usize) -> bool {
        self.classes[a] == self.classes[b]
    }

    pub fn forwards(&self) -> impl Iterator<Item = &(u8, Vec<u8>)> {
        self.forwards.keys()
    }

    /// Reuse existing forwards, including ones recorded earlier in this session.
    pub fn forward(&mut self, kind: u8, name: Vec<u8>) -> Result<TypeId> {
        let key = (kind, name);
        if let Some(&id) = self.forwards.get(&key) {
            return Ok(id);
        }
        ensure!(self.classes.len() + 1 < CHILD_BIT as usize, "too many CTF pointer forwards");
        self.graph.types.push(Type { name: key.1.clone(), root: true, kind: Kind::Forward { kind } });
        self.classes.push(self.count);
        self.count += 1;
        let id = TypeId(self.classes.len() as u32);
        self.forwards.insert(key, id);
        Ok(id)
    }

    /// Clone a unary citation with a new target, retaining its exact local shape.
    pub fn alias(&mut self, source: usize, target: TypeId) -> Result<TypeId> {
        let ty = self.graph.types.get(source).ok_or_else(|| anyhow::anyhow!("CTF shape alias outside graph"))?;
        let (Kind::Typedef(old) | Kind::Const(old) | Kind::Volatile(old) | Kind::Restrict(old)) = ty.kind else {
            bail!("CTF alias requires a typedef or qualifier");
        };
        if target == old {
            return Ok(TypeId(source as u32 + 1));
        }
        ensure!(old.0 != 0 && target.0 != 0, "CTF alias changes void reference");
        ensure!(self.classes.len() + 1 < CHILD_BIT as usize, "too many CTF pointer aliases");
        let mut alias = ty.clone();
        alias.kind.map_refs(|_| target);
        self.graph.types.push(alias);
        self.classes.push(self.classes[source]);
        Ok(TypeId(self.classes.len() as u32))
    }

    /// Change one nonvoid citation, leaving every other part of the shape intact.
    pub fn redirect(&mut self, node: usize, slot: usize, target: TypeId) -> Result<()> {
        let ty = self.graph.types.get_mut(node).ok_or_else(|| anyhow::anyhow!("CTF citation outside graph"))?;
        let id = match &mut ty.kind {
            Kind::Pointer(id)
            | Kind::Typedef(id)
            | Kind::Const(id)
            | Kind::Volatile(id)
            | Kind::Restrict(id)
            | Kind::Slice { base: id, .. } => (slot == 0).then_some(id),
            Kind::Function { returns, .. } if slot == 0 => Some(returns),
            Kind::Function { args, .. } => args.get_mut(slot - 1),
            Kind::Array { element, index, .. } => [element, index].into_iter().nth(slot),
            Kind::Struct { members, .. } | Kind::Union { members, .. } => members.get_mut(slot).map(|m| &mut m.ty),
            Kind::Unknown | Kind::Integer { .. } | Kind::Float { .. } | Kind::Enum { .. } | Kind::Forward { .. } => {
                None
            }
        }
        .ok_or_else(|| anyhow::anyhow!("CTF citation outside type"))?;
        ensure!(id.0 != 0 && target.0 != 0, "CTF citation changes void reference");
        *id = target;
        Ok(())
    }

    pub fn refine(self, limits: Limits) -> Result<Partition> {
        let incoming = incoming(self.graph, limits)?;
        if self.count == self.classes.len() {
            return Ok(singleton(self.count));
        }
        if let Some((partition, _)) = dag::partition(self.graph, &incoming, &self.classes) {
            return Ok(partition);
        }
        let mut blocks = vec![Vec::new(); self.count];
        for (node, &class) in self.classes.iter().enumerate() {
            blocks[class].push(node);
        }
        Ok(refine(incoming, self.classes, blocks).0)
    }
}

/// Partition and preserve initial shapes for a later reference-only rewrite.
pub fn partition_recording_shapes(graph: &mut Graph, limits: Limits) -> Result<(Partition, Recording<'_>)> {
    let mut forwards = HashMap::new();
    let mut forward_slots = 0;
    let incoming = incoming_with(graph, limits, |ty| {
        forward_slots += usize::from(matches!(ty.kind, Kind::Forward { .. }));
    })?;
    forwards.reserve(forward_slots);
    let (part, _, (classes, count)) = partition_with_shapes(
        graph,
        incoming,
        RandomState::new(),
        graph.types.len() - forward_slots,
        |node, ty| {
            let Kind::Forward { kind } = ty.kind else { return None };
            let id = forwards.entry((kind, ty.name.clone())).or_insert(TypeId(node as u32 + 1));
            Some((id.0 - 1) as usize)
        },
        |classes, count| (classes.to_vec(), count),
    );
    Ok((part, Recording { graph, classes, count, forwards }))
}

fn partition_with_hasher<S: BuildHasher>(graph: &Graph, limits: Limits, hasher: S) -> Result<(Partition, usize)> {
    let incoming = incoming(graph, limits)?;
    let (part, visits, _) = partition_with_shapes(graph, incoming, hasher, graph.types.len(), |_, _| None, |_, _| ());
    Ok((part, visits))
}

type Incoming = Vec<Vec<(usize, usize)>>;

fn incoming(graph: &Graph, limits: Limits) -> Result<Incoming> {
    incoming_with(graph, limits, |_| {})
}

fn incoming_with(graph: &Graph, limits: Limits, mut visit: impl FnMut(&Type)) -> Result<Incoming> {
    let n = graph.types.len();
    ensure!(n <= limits.max_types, "CTF graph exceeds type limit");
    ensure!(n <= u32::MAX as usize, "CTF graph exceeds type ID range");
    let mut incoming = vec![Vec::new(); n];
    let mut reference_count = 0usize;
    for (source, ty) in graph.types.iter().enumerate() {
        visit(ty);
        let mut slot = 0usize;
        let mut invalid = None;
        ty.kind.for_each_ref(|id| {
            if invalid.is_some() {
                return;
            }
            if reference_count == limits.max_references {
                invalid = Some("reference limit");
                return;
            }
            reference_count += 1;
            if id.0 as usize > n {
                invalid = Some("invalid reference");
                return;
            }
            if id.0 != 0 {
                incoming[id.0 as usize - 1].push((source, slot));
            }
            slot += 1;
        });
        if let Some(reason) = invalid {
            bail!("CTF graph type {}: {reason}", source + 1);
        }
    }

    Ok(incoming)
}

fn partition_with_shapes<S: BuildHasher, T>(
    graph: &Graph,
    incoming: Incoming,
    hasher: S,
    seed_capacity: usize,
    mut first_forward: impl FnMut(usize, &Type) -> Option<usize>,
    record: impl FnOnce(&[usize], usize) -> T,
) -> (Partition, usize, T) {
    let n = graph.types.len();
    // Hashing only indexes candidates: HashMap also compares every complete
    // shape for equality, so even deliberate hash collisions cannot merge types.
    let mut seeds = HashMap::with_capacity_and_hasher(seed_capacity, hasher);
    let mut class_of = Vec::with_capacity(n);
    let mut forward_count = 0;
    for (node, ty) in graph.types.iter().enumerate() {
        let next = seeds.len() + forward_count;
        // A recording needs forward identities later. Use its index to
        // seed those shapes directly instead of hashing each name twice.
        let block = match first_forward(node, ty) {
            Some(first) if first != node => class_of[first],
            Some(_) => {
                forward_count += 1;
                next
            }
            None => *seeds.entry(ty.shape()).or_insert(next),
        };
        class_of.push(block);
    }
    let count = seeds.len() + forward_count;
    drop(seeds);
    let shapes = record(&class_of, count);
    let (part, visits) = if count == n {
        (singleton(n), 0)
    } else if let Some(result) = dag::partition(graph, &incoming, &class_of) {
        result
    } else {
        let mut blocks = vec![Vec::new(); count];
        for (node, &class) in class_of.iter().enumerate() {
            blocks[class].push(node);
        }
        refine(incoming, class_of, blocks)
    };
    (part, visits, shapes)
}

fn singleton(count: usize) -> Partition {
    Partition { class_of: (0..count).collect(), classes: (0..count).map(|node| vec![node]).collect() }
}

fn refine(incoming: Incoming, mut class_of: Vec<usize>, blocks: Vec<Vec<usize>>) -> (Partition, usize) {
    let n = incoming.len();
    // Every block is a range in one node permutation. Per-block Vec capacities
    // would retain removed nodes' storage after each split, accumulating memory
    // proportional to refinement work rather than to the graph itself.
    let mut nodes = Vec::with_capacity(n);
    let mut blocks: Vec<_> = blocks
        .into_iter()
        .map(|block| {
            let start = nodes.len();
            nodes.extend(block);
            start..nodes.len()
        })
        .collect();
    let mut position = vec![0; n];
    for (pos, &node) in nodes.iter().enumerate() {
        position[node] = pos;
    }
    let mut pending: VecDeque<usize> = (0..blocks.len()).collect();
    let mut queued = vec![true; blocks.len()];
    let mut edge_visits = 0;
    while let Some(splitter) = pending.pop_front() {
        queued[splitter] = false;
        let mut by_slot: HashMap<usize, Vec<usize>> = HashMap::new();
        // Snapshot the complete splitter before any splitting: it may itself
        // be split below, including by one of its own reference slots.
        for &node in &nodes[blocks[splitter].clone()] {
            for &(source, slot) in &incoming[node] {
                edge_visits += 1;
                by_slot.entry(slot).or_default().push(source);
            }
        }
        for sources in by_slot.into_values() {
            let mut touched: HashMap<usize, Vec<usize>> = HashMap::new();
            for source in sources {
                touched.entry(class_of[source]).or_default().push(source);
            }
            for (block, selected) in touched {
                if selected.len() == blocks[block].len() {
                    continue;
                }
                let new_block = blocks.len();
                let end = blocks[block].end;
                let mut cursor = end;
                // Each source has at most one outgoing edge in a given slot,
                // so selected has no duplicates. Remove only selected nodes;
                // scanning the unselected complement makes chains quadratic.
                for node in selected {
                    let pos = position[node];
                    cursor -= 1;
                    let last = nodes[cursor];
                    nodes.swap(pos, cursor);
                    position[last] = pos;
                    position[node] = cursor;
                    class_of[node] = new_block;
                }
                blocks[block].end = cursor;
                blocks.push(cursor..end);
                queued.push(false);
                let schedule =
                    if queued[block] || blocks[new_block].len() <= blocks[block].len() { new_block } else { block };
                if !queued[schedule] {
                    queued[schedule] = true;
                    pending.push_back(schedule);
                }
            }
        }
    }

    // The refinement order deliberately has no bearing on output IDs. Walking
    // the original nodes makes classes and members canonical by first occurrence.
    let mut canonical = vec![usize::MAX; blocks.len()];
    let mut classes: Vec<Vec<usize>> = Vec::with_capacity(blocks.len());
    for (node, block) in class_of.iter_mut().enumerate() {
        if canonical[*block] == usize::MAX {
            canonical[*block] = classes.len();
            classes.push(Vec::new());
        }
        *block = canonical[*block];
        classes[*block].push(node);
    }
    (Partition { class_of, classes }, edge_visits)
}

#[test]
fn recording_empty_graph_still_returns_shapes() {
    let mut graph = Graph::default();
    let (part, shapes) = partition_recording_shapes(&mut graph, Limits::default()).unwrap();
    assert!(shapes.classes.is_empty());
    assert_eq!(shapes.count, 0);
    assert_eq!(part.classes, partition(&graph, Limits::default()).unwrap().classes);
}

#[cfg(test)]
mod tests;
