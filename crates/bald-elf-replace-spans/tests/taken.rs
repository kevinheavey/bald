use bald_elf_replace_spans::Taken;

#[test]
fn the_last_byte_can_be_occupied() {
    let mut taken = Taken::default();
    taken.push((u64::MAX, 1));
    assert!(taken.meets(u64::MAX, 1));
    assert!(taken.meets(u64::MAX - 1, 2));
    assert!(!taken.meets(u64::MAX, 0));
    taken.push((u64::MAX - 1, 2));
    assert!(taken.meets(u64::MAX, 0));
}

#[test]
fn a_point_at_the_limit_meets_only_the_strict_interior() {
    let mut taken = Taken::default();
    taken.push((u64::MAX, 0));
    assert!(!taken.meets(u64::MAX, 2));
    assert!(!taken.meets(u64::MAX - 1, 1));
    assert!(taken.meets(u64::MAX - 1, 2));
}

#[test]
fn insertion_and_lookup_agree_with_wide_arithmetic_at_both_edges() {
    let addresses = [0, 1, 2, 3, u64::MAX / 2, u64::MAX - 2, u64::MAX - 1, u64::MAX];
    let sizes = [0, 1, 2, 3, u64::MAX];
    let ranges: Vec<_> = addresses.into_iter().flat_map(|at| sizes.map(|n| (at, n))).collect();
    for &first in &ranges {
        for &second in &ranges {
            let mut taken = Taken::default();
            taken.push(first);
            taken.push(second);
            for &(start, size) in &ranges {
                let expected = [first, second].into_iter().any(|(at, len)| {
                    u128::from(start) < u128::from(at) + u128::from(len)
                        && u128::from(at) < u128::from(start) + u128::from(size)
                });
                assert_eq!(taken.meets(start, size), expected, "{first:?} {second:?} ({start}, {size})");
            }
        }
    }
}

#[test]
fn a_shared_boundary_becomes_occupied_only_when_a_section_crosses_it() {
    let mut taken = Taken::default();
    for range in [(20, 5), (25, 5), (15, 5), (20, 0)] {
        taken.push(range);
    }
    assert!(!taken.meets(20, 0));
    assert!(!taken.meets(25, 0));
    taken.push((18, 9));
    assert!(taken.meets(20, 0));
    assert!(taken.meets(25, 0));
    assert!(!taken.meets(15, 0));
    assert!(!taken.meets(30, 0));
}
