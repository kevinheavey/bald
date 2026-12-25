//! Mixed comparators require GNU's repeated per-pattern tree insertions.
//! Reference: https://gnu.googlesource.com/binutils-gdb/+/refs/tags/binutils-2_42/ld/ldlang.c
use bald_input_origin::Source;
use bald_script_sections::InputSpec;
use bald_script_sort_kind::SortKind;
use std::cmp::Ordering;
const NONE: usize = usize::MAX;
struct Node {
    item: usize,
    left: usize,
    right: usize,
}

/// One input, inserted for one pattern that matches it.
#[derive(Clone, Copy)]
struct Insertion {
    /// How many came before it.
    at: usize,
    item: usize,
    kind: SortKind,
}

/// Return each input's first in-order occurrence. `absent` inputs compare
/// greater than all before them and less than all after them. `total` tells
/// whether `compare` with this kind is a total order of the others.
pub fn order<'a>(
    spec: &InputSpec,
    len: usize,
    sorted_files: bool,
    descriptor: impl Fn(usize) -> (Source<'a>, &'a [u8]),
    compare: impl Fn(SortKind, usize, usize) -> Ordering,
    total: impl Fn(SortKind) -> bool,
    absent: impl Fn(usize) -> bool,
) -> Vec<usize> {
    // ldlang.c's prefix tree registers the statement for every pattern.
    // Each visited registration calls the whole statement's matching loop.
    let prefixes: Vec<_> = spec
        .sections()
        .iter()
        .map(|pattern| {
            if let Some(exact) = pattern.exact_name() {
                return (exact.to_vec(), true);
            }
            let expression = pattern.expression_bytes();
            let mut prefix = Vec::new();
            let mut at = 0;
            while at < expression.len() && !matches!(expression[at], b'*' | b'?' | b'[') {
                let byte = expression[at];
                at += 1;
                if byte == b'\\' && expression.get(at) == Some(&b'\\') {
                    at += 1;
                }
                prefix.push(byte);
            }
            (prefix, false)
        })
        .collect();
    let mut insertions = Vec::with_capacity(len);
    for item in 0..len {
        let (source, name) = descriptor(item);
        let visits = prefixes
            .iter()
            .filter(|(prefix, exact)| if *exact { name == prefix } else { name.starts_with(prefix) })
            .count();
        for _ in 0..visits {
            for (index, pattern) in spec.sections().iter().enumerate() {
                if !pattern.matches(name)
                    || spec.file.scopes().is_some_and(|scope| !scope.section_matches(index, source))
                {
                    continue;
                }
                let kind = spec.pattern_sorts().get(index).map_or(spec.sort, |&(kind, _)| kind);
                insertions.push(Insertion { at: insertions.len(), item, kind });
            }
        }
    }
    let kind = sorted_kind(insertions.iter().filter(|insertion| !absent(insertion.item)));
    let ordered = match kind {
        Some(kind) if total(kind) => {
            let (without, present): (Vec<_>, _) = insertions.into_iter().partition(|insertion| absent(insertion.item));
            restore(sort(present, kind, sorted_files, compare), &without)
        }
        _ => tree(&insertions, sorted_files, compare),
    };
    let mut result = Vec::with_capacity(len);
    let mut seen = vec![false; len];
    for Insertion { item, .. } in ordered {
        if !seen[item] {
            seen[item] = true;
            result.push(item);
        }
    }
    result.extend((0..len).filter(|&item| !seen[item]));
    result
}

/// The one way in which patterns sort these insertions, if there is only one.
fn sorted_kind<'a>(insertions: impl Iterator<Item = &'a Insertion>) -> Option<SortKind> {
    let mut kinds = insertions.map(|insertion| insertion.kind).filter(|&kind| kind != SortKind::None);
    let first = kinds.next().unwrap_or(SortKind::None);
    kinds.all(|kind| kind == first).then_some(first)
}

/// Put the absent ones back: each lengthened the tree's right edge.
fn restore(sorted: Vec<Insertion>, absent: &[Insertion]) -> Vec<Insertion> {
    if absent.is_empty() {
        return sorted;
    }
    // How many of `sorted` precede each insertion if it went to that edge.
    let mut before = vec![0; sorted.len() + absent.len()];
    for (place, insertion) in sorted.iter().enumerate() {
        before[insertion.at] = place + 1;
    }
    let mut most = 0;
    for count in &mut before {
        most = most.max(*count);
        *count = most;
    }
    let mut result = Vec::with_capacity(before.len());
    let mut absent = absent.iter().copied().peekable();
    for (place, insertion) in sorted.into_iter().enumerate() {
        while let Some(next) = absent.next_if(|next| before[next.at] <= place) {
            result.push(next);
        }
        result.push(insertion);
    }
    result.extend(absent);
    result
}

/// What `tree` returns, if `compare` with `kind` is a total order and each
/// insertion has that kind or none.
fn sort(
    mut insertions: Vec<Insertion>,
    kind: SortKind,
    sorted_files: bool,
    compare: impl Fn(SortKind, usize, usize) -> Ordering,
) -> Vec<Insertion> {
    let less = |a: &Insertion, b: &Insertion| compare(kind, a.item, b.item);
    if insertions.iter().all(|insertion| insertion.kind == kind) {
        // Equal inputs go right of each other: a stable sort.
        if kind != SortKind::None || sorted_files {
            insertions.sort_by(less);
        }
        return insertions;
    }
    let by_file = |a: &Insertion, b: &Insertion| compare(SortKind::None, a.item, b.item);
    if sorted_files {
        insertions.sort_by(by_file);
    }
    let mut result = Vec::with_capacity(insertions.len());
    for file in insertions.chunk_by(|a, b| !sorted_files || by_file(a, b).is_eq()) {
        // Unsorted inputs, and sorted ones not below any before them, lengthen
        // the tree's right edge. The others go left of the first input on it
        // that is greater, which is greater than all before it too.
        let mut edge = 0;
        let mut greatest: Vec<(usize, &Insertion)> = Vec::new();
        let mut placed = Vec::with_capacity(file.len());
        for insertion in file {
            let left = if insertion.kind == SortKind::None {
                None
            } else {
                let at = greatest.partition_point(|(_, other)| !less(insertion, other).is_lt());
                greatest.get(at).map(|&(place, _)| place)
            };
            placed.push((left.unwrap_or(edge), left.is_none(), insertion));
            if left.is_none() {
                if greatest.last().is_none_or(|(_, last)| less(insertion, last).is_gt()) {
                    greatest.push((edge, insertion));
                }
                edge += 1;
            }
        }
        placed.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)).then_with(|| less(a.2, b.2)));
        result.extend(placed.iter().map(|&(.., insertion)| *insertion));
    }
    result
}

/// Insert each into a binary tree as GNU ld does, and read it in order.
fn tree(
    insertions: &[Insertion],
    sorted_files: bool,
    compare: impl Fn(SortKind, usize, usize) -> Ordering,
) -> Vec<Insertion> {
    let mut nodes: Vec<Node> = Vec::with_capacity(insertions.len());
    let mut root = NONE;
    let mut rightmost = NONE;
    for &Insertion { item, kind, .. } in insertions {
        let id = nodes.len();
        nodes.push(Node { item, left: NONE, right: NONE });
        if root == NONE {
            root = id;
            rightmost = id;
            continue;
        }
        let mut parent = if kind == SortKind::None && !sorted_files { rightmost } else { root };
        loop {
            let left = (kind != SortKind::None || sorted_files) && compare(kind, item, nodes[parent].item).is_lt();
            let slot = if left { &mut nodes[parent].left } else { &mut nodes[parent].right };
            if *slot == NONE {
                *slot = id;
                if !left && parent == rightmost {
                    rightmost = id;
                }
                break;
            }
            parent = *slot;
        }
    }
    let mut result = Vec::with_capacity(nodes.len());
    let mut stack = Vec::new();
    let mut node = root;
    while node != NONE || !stack.is_empty() {
        while node != NONE {
            stack.push(node);
            node = nodes[node].left;
        }
        let top = stack.pop().unwrap();
        result.push(insertions[top]);
        node = nodes[top].right;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::{Insertion, restore, sort, sorted_kind, tree};
    use bald_script_sort_kind::SortKind;

    #[test]
    fn a_sort_gives_the_order_of_the_tree() {
        let mut state = 1u64;
        let mut random = |below: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 33) as usize % below
        };
        for round in 0..20_000 {
            let len = 1 + random(12);
            let keys: Vec<_> = (0..len).map(|_| (random(3), random(1 + round % 9))).collect();
            let sorted_files = round % 2 == 0;
            let compare = |kind: SortKind, a: usize, b: usize| {
                let files = if sorted_files { keys[a].0.cmp(&keys[b].0) } else { std::cmp::Ordering::Equal };
                files.then_with(|| if kind == SortKind::None { files } else { keys[a].1.cmp(&keys[b].1) })
            };
            let unsorted = random(4);
            let mut insertions = Vec::new();
            for item in 0..len {
                for _ in 0..=usize::from(random(5) == 0) {
                    let kind = if random(3) < unsorted { SortKind::None } else { SortKind::ByName };
                    insertions.push(Insertion { at: insertions.len(), item, kind });
                }
            }
            let missing = if round % 3 == 0 { random(1 << 12) } else { 0 };
            let absent = |item: usize| missing >> item & 1 != 0;
            let expected =
                tree(
                    &insertions,
                    sorted_files,
                    |kind, a, b| {
                        if absent(a) || absent(b) { a.cmp(&b) } else { compare(kind, a, b) }
                    },
                );
            let (without, present): (Vec<_>, Vec<_>) = insertions.iter().partition(|insertion| absent(insertion.item));
            let kind = sorted_kind(present.iter()).unwrap();
            let sorted = restore(sort(present, kind, sorted_files, compare), &without);
            let items = |all: Vec<Insertion>| all.iter().map(|insertion| insertion.at).collect::<Vec<_>>();
            assert_eq!(items(sorted), items(expected), "{keys:?}");
        }
    }

    /// A tree of them would be as deep as there are inputs.
    #[test]
    fn inputs_that_come_in_order_are_sorted_fast() {
        for unsorted in [usize::MAX, 2] {
            let insertions: Vec<_> = (0..1_000_000)
                .map(|item| Insertion {
                    at: item,
                    item,
                    kind: if item % unsorted == 1 { SortKind::None } else { SortKind::ByName },
                })
                .collect();
            let sorted = sort(insertions, SortKind::ByName, false, |_, a, b| a.cmp(&b));
            assert!(sorted.iter().map(|insertion| insertion.item).eq(0..1_000_000));
        }
    }
}
