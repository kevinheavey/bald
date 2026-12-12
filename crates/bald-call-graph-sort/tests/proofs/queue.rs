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
