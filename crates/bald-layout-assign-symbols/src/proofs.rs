use super::{SymbolChunks, symbol_starts};

// Record identity is the original input index. Two serial passes supply
// an oracle independent of counts, chunk boundaries and prefix sums.
#[kani::proof]
#[kani::unwind(5)]
fn optional_records_preserve_order_and_origin() {
    let order = kani::any::<[u8; 4]>().map(|x| usize::from(x & 3));
    let mut used = [false; 4];
    for i in order {
        kani::assume(!used[i]);
        used[i] = true;
    }
    let present: [bool; 4] = kani::any();
    let local: [bool; 4] = kani::any();
    let records: [_; 4] = std::array::from_fn(|i| present[i].then_some(i));
    let keep: bool = kani::any();
    let chunks = SymbolChunks::<_, _, 2> { records: &records, order: &order, local: |&i: &usize| local[i] };
    let counts = [chunks.count(0), chunks.count(1)];
    let (starts, locals, total) = symbol_starts(&counts);
    let mut symbols = [None; 4];
    let mut origins = [None; 4];
    for c in [1, 0] {
        chunks.scatter(
            c,
            starts[c],
            |i, l| ((i, l), i),
            |slot, sym| {
                assert!(slot < total && symbols[slot].is_none());
                symbols[slot] = Some(sym);
            },
            keep.then_some(|slot: usize, id| {
                assert!(slot < total && origins[slot].is_none());
                origins[slot] = Some(id);
            }),
        );
    }
    let mut len = 0;
    for want in [true, false] {
        for i in order {
            if present[i] && local[i] == want {
                assert_eq!(symbols[len], Some((i, want)));
                assert_eq!(origins[len], keep.then_some(i));
                len += 1;
            }
        }
        if want {
            assert_eq!(locals, len);
        }
    }
    assert_eq!(total, len);
    kani::cover!(len == 0, "all skipped");
    kani::cover!(keep && locals == 2 && len == 4 && order[0] == 3, "origins and a permutation");
    kani::cover!(!keep && len == 3 && locals == 1, "one skip without origins");
}
