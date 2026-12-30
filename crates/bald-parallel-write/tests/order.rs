use bald_parallel_write::{SeededOnce, append_runs, in_ordinal_order, par_flatten};

#[test]
fn ordinal_order_crosses_word_and_block_boundaries() {
    let boundary = 4096 * 64;
    let parts = vec![vec![boundary, 63], vec![], vec![boundary - 1, 64, 0], vec![boundary + 7]];
    let parts = parts.into_iter().map(|part| part.into_iter().map(|i| (i, i)).collect()).collect();
    let out = bald_test_support_par::par(|par| in_ordinal_order(par, parts, boundary + 8));
    assert_eq!(out, [0, 63, 64, boundary - 1, boundary, boundary + 7]);
}

#[test]
#[should_panic(expected = "duplicate ordinal")]
fn duplicate_in_a_different_shard() {
    bald_test_support_par::par(|par| in_ordinal_order(par, vec![vec![(5, "one")], vec![(5, "two")]], 100));
}

#[test]
#[should_panic(expected = "ordinal outside range")]
fn ordinal_in_padding() {
    bald_test_support_par::par(|par| in_ordinal_order(par, vec![vec![(65, ())]], 65));
}

#[test]
fn par_flatten_preserves_order_and_moves_owned_values() {
    let parts: Vec<Vec<String>> = (0..50).map(|part| (0..part % 7).map(|i| format!("{part}.{i}")).collect()).collect();
    let expected: Vec<String> = parts.iter().flatten().cloned().collect();
    assert_eq!(bald_test_support_par::par(|par| par_flatten(par, parts)), expected);
}

#[test]
fn par_concat_keeps_the_order() {
    let parts: Vec<Vec<u32>> = (0..50).map(|part| (0..part % 7).map(|i| part * 10 + i).collect()).collect();
    let expected: Vec<u32> = parts.iter().flatten().copied().collect();
    assert_eq!(bald_test_support_par::par(|par| bald_parallel_write::par_concat(par, &parts)), expected);
    assert!(bald_test_support_par::par(|par| bald_parallel_write::par_concat::<u8>(par, &[])).is_empty());
}

#[test]
fn parallel_flatten_leaves_room_for_trailing_records_even_without_input() {
    use bald_parallel_write::par_flatten_with_capacity;
    bald_test_support_par::par(|par| {
        for parts in [vec![], vec![vec![]], vec![vec![1, 2], vec![], vec![3]]] {
            let expected: Vec<_> = parts.iter().flatten().copied().collect();
            let output = par_flatten_with_capacity(par, parts, 64);
            assert_eq!(output, expected);
            assert!(output.capacity() >= 64);
        }
    });
}

#[test]
#[should_panic(expected = "combined run length overflow")]
fn flatten_rejects_overflow_even_for_zero_sized_values() {
    let parts = vec![vec![(); usize::MAX], vec![()]];
    bald_test_support_par::par(|par| par_flatten(par, parts));
}

#[test]
fn flatten_drops_each_owned_item_once_after_publication() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    struct Token<'a>(&'a AtomicUsize);
    impl Drop for Token<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    let counts = [const { AtomicUsize::new(0) }; 3];
    let parts = vec![vec![Token(&counts[0])], vec![], vec![Token(&counts[1]), Token(&counts[2])]];
    let out = bald_test_support_par::par(|par| par_flatten(par, parts));
    assert_eq!(out.len(), 3);
    assert!(counts.iter().all(|n| n.load(Ordering::Relaxed) == 0));
    drop(out);
    assert!(counts.iter().all(|n| n.load(Ordering::Relaxed) == 1));
}

#[test]
fn flatten_distributes_large_parts_in_order_and_keeps_append_capacity() {
    let expected: Vec<_> = (0..32_768).collect();
    let capacity = expected.len() + 1024;
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let mut parts: Vec<_> = expected.chunks(1000).map(<[_]>::to_vec).collect();
        parts.insert(10, vec![]);
        let output = bald_test_support_par::install(&pool, |par| {
            bald_parallel_write::par_flatten_with_capacity(par, parts, capacity)
        });
        assert_eq!(output, expected);
        assert!(output.capacity() >= capacity);
    }
}

#[test]
fn parallel_append_keeps_the_prefix_when_reserve_grows() {
    const PARALLEL_APPEND: usize = 1 << 14;
    let a = vec![2; PARALLEL_APPEND - 1];
    let b = [3, 4];
    let mut out = vec![1];
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    bald_test_support_par::par(|par| append_runs(par, Some(&pool), &mut out, [a.as_slice(), &[], &b].into_iter()));
    assert_eq!(out[0], 1);
    assert_eq!(out[1..PARALLEL_APPEND], a);
    assert_eq!(out[PARALLEL_APPEND..], b);
}

#[test]
fn seeded_once_builds_and_publishes_one_value() {
    let cell = SeededOnce::new(21u64);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| assert_eq!(cell.get_or_init(|seed| seed * 2), 42));
        }
    });
    assert_eq!(cell.get(), Some(42));
}

#[test]
fn indexed_runs_keep_their_positions_across_empty_splits() {
    use bald_parallel_write::runs;
    use rayon::prelude::*;

    let sizes: Vec<usize> = (0..2048).map(|i| if i % 9 == 0 { i % 19 } else { 0 }).collect();
    let mut offsets = vec![0usize];
    for size in sizes {
        offsets.push(offsets.last().unwrap() + size);
    }
    let expected = (0..*offsets.last().unwrap()).collect::<Vec<_>>();
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let values = bald_test_support_par::install(&pool, |par| {
            let jobs = par.into_iter(0..offsets.len() - 1).map(|i| offsets[i]..offsets[i + 1]);
            runs::collect(jobs, |i| offsets[i])
        });
        assert_eq!(values, expected);
    }
}

#[test]
fn rejected_run_drops_all_owned_items_once() {
    use bald_parallel_write::runs;
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Token<'a>(&'a AtomicUsize);
    impl Drop for Token<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    let counters = [const { AtomicUsize::new(0) }; 4];
    let result = std::panic::catch_unwind(|| {
        let jobs =
            vec![vec![Token(&counters[0]), Token(&counters[1])], vec![Token(&counters[2])], vec![Token(&counters[3])]];
        bald_test_support_par::par(|par| runs::collect(par.into_iter(jobs).map(Vec::into_iter), |i| [0, 2, 2, 4][i]))
    });
    assert!(result.is_err());
    assert!(counters.iter().all(|c| c.load(Ordering::Relaxed) == 1));
}
