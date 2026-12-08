#![cfg(kani)]

use bald_wasm_values::reachable::Reachable;

#[kani::proof]
#[kani::unwind(5)]
fn late_roots_only_mark_their_own_object_and_function() {
    // The first object straddles a bitmap word; the empty object between it
    // and the final four-function object must not shift either object's indices.
    let early = usize::from(kani::any::<u8>() & 63);
    let tail: bool = kani::any();
    let last = kani::any::<u8>() & 15;
    let mut live = Reachable::from_bits(vec![(0, 65), (2, 0), (2, 4)], vec![1 << early, u64::from(tail), last.into()]);
    let initial = |(row, column): (usize, usize)| match row {
        0 => column == early || (tail && column == 64),
        2 => column < 4 && last & (1 << column) != 0,
        _ => false,
    };

    let late =
        if kani::any() { (0, usize::from(kani::any::<u8>() % 65)) } else { (2, usize::from(kani::any::<u8>() & 3)) };
    let added = live.insert(late);
    assert_eq!(added, !initial(late));
    assert!(!live.insert(late));

    let expected = |point| initial(point) || point == late;
    let query = (usize::from(kani::any::<u8>()), usize::from(kani::any::<u8>()));
    let reported_live = live.contains(&query);
    assert_eq!(reported_live, expected(query));

    let Reachable::Bits { count, .. } = live else { unreachable!() };
    assert_eq!(count, 1 + usize::from(tail) + last.count_ones() as usize + usize::from(added));
    kani::cover!(late == (0, 64) && added && last == 15);
    kani::cover!(late == (0, early) && !added && query.0 == 1 && !reported_live);
}

#[kani::proof]
#[kani::unwind(2)]
fn reported_liveness_agrees_with_layout_for_a_partial_word() {
    let width = 1 + usize::from(kani::any::<u8>() & 63);
    let function = usize::from(kani::any::<u8>() & 63);
    kani::assume(function < width);
    let live = Reachable::from_bits(vec![(0, width)], vec![1u64 << function]);
    let query = usize::from(kani::any::<u8>());
    let reported_live = live.contains(&(0, query));
    let layout = live.into_sorted_positions();
    assert_eq!(layout.len(), 1);
    assert_eq!(layout[0], (0, function));
    assert_eq!(reported_live, layout[0] == (0, query));
    kani::cover!(width == 1);
    kani::cover!(query == 63 && reported_live);
}
