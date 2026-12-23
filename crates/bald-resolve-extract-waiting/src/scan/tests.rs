use super::{Ties, Waiting};
use bald_resolve_scan_order::Visit;
use std::cmp::Reverse;

fn tie(target: u32, position: u32) -> u64 {
    (u64::from(target) << 32) | u64::from(position)
}

#[test]
fn waiting_and_arriving_ties_pop_in_member_then_position_order() {
    let value = |step: u32| tie(step.wrapping_mul(2_654_435_761) % 37, step.wrapping_mul(40_503) % 10_007);
    for split in [0, 1, 2500, 4999, 5000] {
        let mut ties = Ties::new((0..split).map(value).collect());
        let mut expected: Vec<u64> = (0..split).map(value).collect();
        expected.sort_unstable();
        let mut expected = expected.into_iter().map(Reverse).collect::<std::collections::BinaryHeap<_>>();
        for step in split..5000 {
            ties.arrived.push(Reverse(value(step)));
            expected.push(Reverse(value(step)));
            if step % 3 == 0 {
                assert_eq!(ties.peek(), expected.peek().map(|tie| tie.0));
                assert_eq!(ties.pop(), expected.pop().map(|tie| tie.0));
            }
        }
        while let Some(Reverse(least)) = expected.pop() {
            assert_eq!(ties.pop(), Some(least));
        }
        assert!(ties.is_empty() && ties.pop().is_none());
    }
}

#[test]
fn discard_drops_one_members_next_ties_of_this_visit_only() {
    let (now, later) = (Visit::from_sweep_key(5), Visit::from_sweep_key(9));
    let mut waiting = Waiting::default();
    // One tie makes `now` current. The rest arrive, some for a later visit.
    for (visit, target, position) in
        [(now, 1, 4), (now, 3, 9), (later, 1, 6), (now, 3, 2), (now, 5, 1), (now, 1, 8), (later, 3, 7), (now, 3, 5)]
    {
        waiting.push(visit, target, position);
    }
    let popped = |waiting: &mut Waiting| waiting.pop().map(|(visit, sweep, at)| (visit.sweep_key(sweep), at));
    assert_eq!(popped(&mut waiting), Some((5, 4)));
    waiting.discard_current(1);
    assert_eq!(popped(&mut waiting), Some((5, 2)));
    waiting.push(now, 2, 11);
    // Another member's reference is next: member 3's stay until their turn.
    waiting.discard_current(3);
    assert_eq!(popped(&mut waiting), Some((5, 11)));
    waiting.discard_current(3);
    assert_eq!(popped(&mut waiting), Some((5, 1)));
    waiting.discard_current(1);
    assert_eq!(popped(&mut waiting), Some((9, 6)));
    assert_eq!(popped(&mut waiting), Some((9, 7)));
    assert_eq!(popped(&mut waiting), None);
}
