use super::{Key, Queue};
#[kani::proof]
#[kani::unwind(3)]
fn remove_preserves_queue_and_positions() {
    let scores: [u8; 6] = kani::any();
    let key = |i: usize| Key(i64::from(scores[i]), 0, 0, i);
    // Label edges by their initial positions. Build a valid heap directly,
    // independently of the production insertion path.
    let mut queue =
        Queue { heap: vec![key(0), key(1), key(2), key(3), key(4), key(5)], positions: vec![0, 1, 2, 3, 4, 5] };
    kani::assume(key(0) <= key(1) && key(0) <= key(2) && key(1) <= key(3) && key(1) <= key(4) && key(2) <= key(5));
    let at = usize::from(kani::any::<u8>());
    kani::assume(at < 6);
    queue.remove_at(at);
    assert_eq!(queue.positions[at], usize::MAX);
    assert_eq!(queue.heap.len(), 5);
    let i: usize = kani::any();
    kani::assume(i < 5);
    {
        let live = queue.heap[i];
        assert!(live.3 != at && live == key(live.3));
        assert_eq!(queue.positions[live.3], i);
        if i > 0 {
            assert!(queue.heap[(i - 1) / 2] <= live);
        }
    }
    let first = queue.heap[0];
    assert!(first.3 != at && first == key(first.3));
    let i: usize = kani::any();
    kani::assume(i < 6);
    {
        if i != at {
            assert!(first <= key(i));
        }
    }
    kani::cover!(at == 3 && key(5) < key(1), "tail bubbles up");
    kani::cover!(at == 0 && key(5) > key(1), "tail moves down");
    kani::cover!(at == 5, "remove last");
}

// The flat list is indexed by edge. Use the tuple's lexicographic order,
// independent of Key::cmp and of the heap's sift direction.
fn fields(key: Key) -> (i64, u64, u64, usize) {
    (key.0, key.1, key.2, key.3)
}

// There are seven keys including the replacement. Three bits each for the
// source and destination suffice for seven distinct ranks or any ties.
fn ranked(bits: i16, edge: usize) -> Key {
    Key(i64::from(bits >> 6), (bits as u64 >> 3) & 7, bits as u64 & 7, edge)
}

fn check_live(queue: &Queue, flat: &[Key; 6], absent: Option<usize>, probe: usize) {
    assert!(queue.heap.len() == 6 - usize::from(absent.is_some()));
    assert!(queue.positions.len() == 6);
    if let Some(edge) = absent {
        assert!(queue.positions[edge] == usize::MAX);
    }
    // Each occupied slot holds the expected key and has a unique back
    // pointer. Together with length and absence this covers every survivor.
    if probe < queue.heap.len() {
        let live = queue.heap[probe];
        assert!(Some(live.3) != absent);
        assert!(fields(live) == fields(flat[live.3]));
        assert!(queue.positions[live.3] == probe);
        if probe != 0 {
            assert!(fields(queue.heap[(probe - 1) / 2]) <= fields(live));
        }
    }
}

// Removing a member of the six-element heap leaves room for its
// replacement. Check this precondition instead of modeling a reallocation.
#[allow(dead_code, reason = "named by kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(heap: &mut Vec<T, A>, key: T) {
    assert!(heap.push_within_capacity(key).is_ok());
}

#[kani::proof]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(3)]
fn replacing_an_edge_preserves_survivors_and_pops_the_minimum() {
    let bits: [i16; 6] = kani::any();
    let [a, b, c, d, e, f] = [
        ranked(bits[0], 0),
        ranked(bits[1], 1),
        ranked(bits[2], 2),
        ranked(bits[3], 3),
        ranked(bits[4], 4),
        ranked(bits[5], 5),
    ];
    // Edge IDs label the initial positions, as in the single removal proof.
    kani::assume(
        fields(a) <= fields(b)
            && fields(a) <= fields(c)
            && fields(b) <= fields(d)
            && fields(b) <= fields(e)
            && fields(c) <= fields(f),
    );
    let mut queue = Queue { heap: vec![a, b, c, d, e, f], positions: vec![0, 1, 2, 3, 4, 5] };
    let mut flat = [a, b, c, d, e, f];
    let changed = usize::from(kani::any::<u8>());
    let probe = usize::from(kani::any::<u8>());
    kani::assume(changed < 6 && probe < 6);

    let old = flat[changed];
    assert!(queue.remove(&old));
    check_live(&queue, &flat, Some(changed), probe);
    let replacement = ranked(kani::any(), changed);
    flat[changed] = replacement;
    assert!(queue.insert(replacement));
    check_live(&queue, &flat, None, probe);

    let first = queue.pop_first().unwrap();
    assert!(fields(first) == fields(flat[first.3]));
    assert!(fields(first) <= fields(flat[probe]));
    check_live(&queue, &flat, Some(first.3), probe);

    kani::cover!(changed == 3 && fields(f) < fields(b), "tail rises on removal");
    kani::cover!(changed == 0 && fields(f) > fields(b), "tail sinks on removal");
    kani::cover!(changed == 5 && first.3 == changed, "replacement rises to the root");
    kani::cover!(changed == 0 && queue.positions[changed] != usize::MAX, "new key survives pop");
    kani::cover!(
        old.0 == replacement.0 && old.1 == replacement.1 && old.2 != replacement.2,
        "replacement differs only in destination"
    );
}
