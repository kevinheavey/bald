use super::{Entry, Index};

// Start just after filtering and sorting. Arbitrary IDs cover both
// duplicate operations and traversal order distinct from operation order.
#[kani::proof]
#[kani::unwind(5)]
fn subtree_pruning_matches_linear_scan() {
    let [a, b, c, x, y, z, lo, hi]: [usize; 8] = kani::any();
    kani::assume(a <= b && b <= c && a < x && b < y && c < z && lo < hi);
    let [p, q, r]: [usize; 3] = kani::any();
    let entry = |start, end, id| Entry { start, end, id, maximum: 0 };
    let mut index = Index {
        entries: vec![entry(a, x, p), entry(b, y, q), entry(c, z, r)],
        #[cfg(test)]
        visited: std::cell::Cell::new(0),
    };
    assert!(index.build(0, 3) == x.max(y).max(z));
    assert!(index.entries[0].maximum == x && index.entries[2].maximum == z);
    let mut hits = Vec::with_capacity(3);
    index.find(0, 3, &(lo..hi), &mut hits);
    let mut n = 0;
    for (id, start, end) in [(p, a, x), (q, b, y), (r, c, z)] {
        if start < hi && lo < end {
            assert!(hits.get(n) == Some(&id));
            n += 1;
        }
    }
    assert!(hits.len() == n);
}

// For a query spanning the whole tree, find visits every ID in input
// order (proved above for three sorted entries). Supply that vector
// directly to isolate the real sort and dedup from allocation growth.
#[allow(dead_code, reason = "called via kani::stub")]
fn three_hits(index: &Index, low: usize, high: usize, range: &std::ops::Range<usize>, hits: &mut Vec<usize>) {
    assert!(low == 0 && high == 3 && range.start == 0 && range.end == 3 && hits.is_empty());
    *hits = vec![index.entries[0].id, index.entries[1].id, index.entries[2].id];
}

#[kani::proof]
#[kani::stub(Index::find, three_hits)]
#[kani::unwind(4)]
fn ordered_deduplicated_results() {
    let [p, q, r]: [usize; 3] = kani::any();
    let entry = |start, id| Entry { start, end: 3, id, maximum: 3 };
    let index = Index {
        entries: vec![entry(0, p), entry(1, q), entry(2, r)],
        #[cfg(test)]
        visited: std::cell::Cell::new(0),
    };
    let hits = index.overlapping(0..3);
    let mut previous = None;
    let probe: usize = kani::any();
    let mut found = false;
    for id in hits {
        assert!(previous.is_none_or(|prev| prev < id));
        previous = Some(id);
        found |= probe == id;
    }
    assert!(found == (probe == p || probe == q || probe == r));
}
