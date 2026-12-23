//! Which merge inputs are left after others were dropped.
use bald_input_types::InputSectionId;

/// The items at these positions.
pub fn pick<T: Copy>(items: &[T], positions: &[usize]) -> Vec<T> {
    let mut picked = Vec::with_capacity(positions.len());
    for &at in positions {
        picked.push(items[at]);
    }
    picked
}

/// The first position from `at` on that holds `input`, or the end.
fn position_from(all: &[InputSectionId], mut at: usize, input: InputSectionId) -> usize {
    while at < all.len() && all[at] != input {
        at += 1;
    }
    at
}

/// The positions in `all` of these inputs, if they are some of `all` in the same order.
pub fn kept_positions(all: &[InputSectionId], inputs: &[InputSectionId]) -> Option<Vec<usize>> {
    let mut keep = Vec::with_capacity(inputs.len());
    let mut at = 0;
    for &input in inputs {
        at = position_from(all, at, input);
        if at == all.len() {
            return None;
        }
        keep.push(at);
        at += 1;
    }
    Some(keep)
}

#[test]
fn kept_positions_follow_the_order_of_the_inputs() {
    let input = |n| InputSectionId::from_usize_unchecked(n / 2, n);
    let all = [1, 2, 5, 7].map(input);
    assert_eq!(kept_positions(&all, &[2, 7].map(input)), Some(vec![1, 3]));
    assert_eq!(kept_positions(&all, &all), Some(vec![0, 1, 2, 3]));
    assert_eq!(kept_positions(&all, &[]), Some(vec![]));
    for other in [&[3][..], &[7, 5], &[1, 1], &[1, 2, 5, 7, 8]] {
        let other: Vec<_> = other.iter().map(|&n| input(n)).collect();
        assert_eq!(kept_positions(&all, &other), None);
    }
}
