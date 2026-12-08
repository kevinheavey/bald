use bald_elf_replace_spans::{Taken, holding};

#[test]
fn ranges_with_different_ends_at_the_address_limit_keep_their_lengths() {
    let top = u64::MAX;
    let baseline = holding([(top - 3, 3)].into_iter());
    assert!(baseline(top, 0));
    assert!(!baseline(top, 1));

    let crossing = holding([(top - 3, 5)].into_iter());
    assert!(crossing(top, 2));
    assert!(!crossing(top, 3));
}

#[test]
fn both_indexes_require_a_single_original_owner() {
    let top = u64::MAX;
    let inputs = [(18, 4), (10, 8), (14, 3), (40, 0), (10, 2), (top - 1, 2), (0, top)];
    let starts = [0, 10, 14, 17, 18, 21, 22, 23, 40, top - 1, top];
    let sizes = [0, 1, 2, 3, 4, 8, top - 1, top];
    for prefix in 0..=inputs.len() {
        let ranges = &inputs[..prefix];
        let mut taken = Taken::default();
        for &range in ranges {
            taken.push(range);
        }
        let reused = taken.holds();
        let released = holding(ranges.iter().copied());
        for start in starts {
            for size in sizes {
                let expected = ranges.iter().any(|&(at, len)| {
                    at <= start && u128::from(start) + u128::from(size) <= u128::from(at) + u128::from(len)
                });
                assert_eq!(
                    (released(start, size), reused(start, size)),
                    (expected, expected),
                    "{ranges:?} ({start}, {size})"
                );
            }
        }
    }
}

#[test]
fn search_windows_straddling_powers_of_two_keep_their_last_owner() {
    for count in [31, 32, 33, 63, 64, 65, 1023, 1024, 1025] {
        let holds = holding((0..count).rev().map(|i| (1 + 4 * i, 2)));
        assert!(!holds(0, 0));
        for i in 0..count {
            let at = 1 + 4 * i;
            assert!(holds(at, 2));
            assert!(holds(at + 2, 0));
            assert!(!holds(at + 1, 2));
            assert!(!holds(at + 3, 0));
        }
    }
}
