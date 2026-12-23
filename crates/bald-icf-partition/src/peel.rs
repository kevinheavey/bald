//! Refinement that renames only the smaller pieces of a class that splits,
//! for graphs whose classes lose a few members in each of many rounds.
use super::{Graph, partition};

/// Continue `refine_classes` after `changed` nodes got new classes: in every
/// class, members none of whose targets changed are equal to each other.
/// Only the others are compared, against each other and one such member. The
/// largest piece keeps the class, so a node is renamed O(log n) times.
pub(super) fn finish(
    par: &bald_par::Par,
    classes: &mut [u32],
    graph: &Graph<'_>,
    mut changed: Vec<usize>,
    hash: &(impl Fn(usize, &[u32]) -> u64 + Sync),
    equal: &(impl Fn(usize, usize, &[u32]) -> bool + Sync),
) {
    let n = classes.len();
    // Each class's members side by side in `order`, at `start` for `len`.
    let mut len = vec![0u32; n];
    for &class in &*classes {
        len[class as usize] += 1;
    }
    let mut start = vec![0u32; n];
    let mut end = 0;
    for (start, len) in start.iter_mut().zip(&len) {
        *start = end;
        end += len;
    }
    let mut order = vec![0u32; n];
    let mut place = start.clone();
    for (node, &class) in classes.iter().enumerate() {
        order[place[class as usize] as usize] = node as u32;
        place[class as usize] += 1;
    }
    let mut place = vec![0u32; n];
    for (at, &node) in order.iter().enumerate() {
        place[node as usize] = at as u32;
    }
    // Classes are only names here: a split takes unused ones.
    let mut unused: Vec<u32> = (0..n as u32).filter(|&class| len[class as usize] == 0).collect();
    let mut moved = vec![0u32; n];
    let (mut touched, mut nodes) = (Vec::new(), Vec::new());
    while !changed.is_empty() {
        // Gather the members to compare at the end of their class.
        for &target in &changed {
            for &node in graph.dependents_of(target) {
                let class = classes[node as usize] as usize;
                let rest = start[class] + len[class] - moved[class];
                let at = place[node as usize];
                if len[class] < 2 || at >= rest {
                    continue;
                }
                if moved[class] == 0 {
                    touched.push(class);
                }
                moved[class] += 1;
                order.swap(at as usize, rest as usize - 1);
                place[order[at as usize] as usize] = at;
                place[node as usize] = rest - 1;
            }
        }
        nodes.clear();
        for &class in &touched {
            let rest = len[class] - moved[class];
            let from = start[class] + rest.saturating_sub(1);
            nodes.extend_from_slice(&order[from as usize..(start[class] + len[class]) as usize]);
        }
        let (pieces, _) = partition(
            par,
            nodes.len(),
            |i| hash(nodes[i] as usize, classes),
            |a, b| {
                let (a, b) = (nodes[a] as usize, nodes[b] as usize);
                classes[a] == classes[b] && equal(a, b, classes)
            },
        );
        changed.clear();
        let mut base = 0;
        for class in touched.drain(..) {
            let rest = len[class] - std::mem::take(&mut moved[class]);
            // The unaffected members but the one compared.
            let unseen = rest.saturating_sub(1);
            let count = (len[class] - unseen) as usize;
            let mut members: Vec<(u32, u32)> =
                pieces[base..][..count].iter().copied().zip(nodes[base..][..count].iter().copied()).collect();
            base += count;
            if members.iter().all(|&(piece, _)| piece == members[0].0) {
                continue;
            }
            // The first piece is the one with the unaffected members.
            members.sort_unstable();
            let first = start[class] + unseen;
            for (at, &(_, node)) in (first..).zip(&members) {
                order[at as usize] = node;
                place[node as usize] = at;
            }
            let mut ranges: Vec<(u32, u32)> = Vec::new();
            let mut from = start[class];
            for piece in members.chunk_by(|a, b| a.0 == b.0) {
                let size = piece.len() as u32 + if ranges.is_empty() { unseen } else { 0 };
                ranges.push((from, size));
                from += size;
            }
            let largest = (0..ranges.len()).max_by_key(|&at| ranges[at].1).unwrap_or(0);
            for (at, &(from, size)) in ranges.iter().enumerate() {
                let name = if at == largest { class } else { unused.pop().expect("a class per node") as usize };
                (start[name], len[name]) = (from, size);
                if at != largest {
                    for &node in &order[from as usize..(from + size) as usize] {
                        classes[node as usize] = name as u32;
                        changed.push(node as usize);
                    }
                }
            }
        }
    }
    // Name every class by its earliest member again.
    let mut first = vec![u32::MAX; n];
    for (node, class) in classes.iter_mut().enumerate() {
        let first = &mut first[*class as usize];
        *first = (*first).min(node as u32);
        *class = *first;
    }
}
