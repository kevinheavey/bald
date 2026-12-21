use bald_test_support_alloc::Requests;
use bald_wasm_binary::Ref;
use bald_wasm_values::reachable::Reachable;
use std::collections::BTreeSet;

#[global_allocator]
static ALLOCATOR: Requests<true> = Requests::new();

fn check(lengths: &[usize], initial: &[Ref], late: &[Ref]) {
    let mut words = Vec::new();
    let mut rows = Vec::new();
    for &len in lengths {
        rows.push((words.len(), len));
        words.resize(words.len() + len.div_ceil(64), 0u64);
    }
    let mut expected = BTreeSet::new();
    for &(row, column) in initial {
        assert!(column < lengths[row]);
        words[rows[row].0 + column / 64] |= 1 << (column % 64);
        expected.insert((row, column));
    }
    let mut live = Reachable::from_bits(rows, words);
    for &position in late {
        assert_eq!(live.insert(position), expected.insert(position));
        assert!(!live.insert(position));
    }
    for (row, len) in lengths.iter().copied().enumerate() {
        for column in (0..=len).chain([usize::MAX]) {
            assert_eq!(live.contains(&(row, column)), expected.contains(&(row, column)));
        }
    }
    assert!(!live.contains(&(usize::MAX, 0)));
    let Reachable::Bits { count, .. } = &live else { unreachable!() };
    assert_eq!(*count, expected.len());
    let (positions, calls) = ALLOCATOR.count(|| live.into_sorted_positions());
    assert_eq!(calls.reallocations, 0);
    assert_eq!(calls.allocations, usize::from(!expected.is_empty()));
    assert_eq!(calls.bytes, expected.len() * size_of::<Ref>());
    assert_eq!(positions.capacity(), expected.len());
    assert!(positions.into_iter().eq(expected));
}

#[test]
fn partial_words_and_late_roots_never_grow_the_result() {
    check(&[], &[], &[]);
    check(&[0, 1, 0, 64, 65], &[], &[]);
    for tail in 1..=64 {
        check(&[tail], &[(0, tail - 1)], &[]);
        check(&[64 + tail], &[], &[(0, 64)]);
        check(&[64 + tail], &[(0, 63), (0, 64)], &[(0, 64)]);
        if tail > 1 {
            check(&[64 + tail], &[(0, 63), (0, 63 + tail)], &[(0, 64)]);
        }
        let lengths = [64 + tail, 0, 4, 128 + tail];
        let all: Vec<_> = lengths.iter().enumerate().flat_map(|(row, &len)| (0..len).map(move |i| (row, i))).collect();
        check(&lengths, &all, &[(3, 128), (0, 0)]);
        check(&lengths, &[], &all);
        check(&lengths, &[(0, 1), (2, 3), (3, 65)], &[(2, 0), (0, 64), (3, 127 + tail), (0, 1)]);
    }
}
