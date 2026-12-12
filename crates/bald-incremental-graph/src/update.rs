// These indexes are queried only by ID; no iteration order contributes to
// the result. Nodes and edges retain their explicit input/canonical order.
fn update_indexed(
    previous: &[Node],
    ids: &[Id],
    edges: &[Vec<usize>],
    roots: &[bool],
    indices: &FxHashSet<Id>,
) -> (Vec<Node>, usize) {
    let unique = indices.len() == ids.len();
    let old: FxHashMap<_, _> = previous.iter().map(|node| (node.id, node)).collect();
    let mut nodes: Vec<_> = ids
        .iter()
        .enumerate()
        .map(|(i, &id)| {
            let mut targets: Vec<_> = edges[i].iter().map(|&j| ids[j]).collect();
            targets.sort_unstable();
            targets.dedup();
            Node { id, edges: targets, root: roots[i], live: false }
        })
        .collect();
    if previous.is_empty() {
        // Every node is dirty on a cold graph. Walk dense indices directly,
        // without allocating a union graph or hashing a dirty set.
        let queue = roots.iter().enumerate().filter_map(|(i, &root)| root.then_some(i)).collect();
        propagate(&mut nodes, edges, queue);
        return (nodes, 0);
    }
    let mut changed = Vec::new();
    for node in previous {
        if !indices.contains(&node.id) {
            changed.push(node.id);
        }
    }
    for node in &nodes {
        if old.get(&node.id).is_none_or(|old| old.root != node.root || old.edges != node.edges) {
            changed.push(node.id);
        }
    }
    let mut dirty = FxHashSet::default();
    if unique && old.len() == previous.len() {
        if changed.is_empty() {
            // Nothing can enter or leave the live closure. Preserve identity
            // state directly, including when nodes were reordered.
            for node in &mut nodes {
                node.live = old[&node.id].live || node.root;
            }
            return (nodes, ids.len());
        }
        // The union walk only needs both adjacency views. Borrow them instead
        // of copying every old and new edge into separately allocated rows.
        let current: FxHashMap<_, _> = nodes.iter().map(|node| (node.id, node)).collect();
        while let Some(id) = changed.pop() {
            if dirty.insert(id) {
                changed.extend(old.get(&id).into_iter().flat_map(|node| node.edges.iter().copied()));
                changed.extend(current.get(&id).into_iter().flat_map(|node| node.edges.iter().copied()));
            }
        }
    } else {
        // Duplicate identities can have several adjacency rows. Preserve the
        // original union of all rows rather than letting a map discard any.
        let mut union = FxHashMap::<Id, Vec<Id>>::default();
        for node in previous.iter().chain(&nodes) {
            union.entry(node.id).or_default().extend(&node.edges);
        }
        while let Some(id) = changed.pop() {
            if dirty.insert(id) {
                changed.extend(union.get(&id).into_iter().flatten().copied());
            }
        }
    }
    let mut queue = Vec::new();
    let mut reused = 0;
    for (i, node) in nodes.iter_mut().enumerate() {
        if unique
            && !dirty.contains(&node.id)
            && let Some(old) = old.get(&node.id)
        {
            node.live = old.live;
            reused += 1;
        }
        node.live |= node.root;
        // Unchanged live nodes are the fixed boundary of the dirty subgraph.
        // Expand them and the roots here, so live doubles as the visited bit.
        if node.live {
            queue.extend(edges[i].iter().copied().filter(|&target| dirty.contains(&ids[target])));
        }
    }
    propagate(&mut nodes, edges, queue);
    (nodes, reused)
}

// Every queued node is dirty. The union walk above follows all current
// edges, so its successors are dirty too, without another identity lookup.
fn propagate(nodes: &mut [Node], edges: &[Vec<usize>], mut queue: Vec<usize>) {
    while let Some(i) = queue.pop() {
        if !std::mem::replace(&mut nodes[i].live, true) {
            queue.extend(&edges[i]);
        }
    }
}
