use super::{SymbolChunks, partition_rows};

// Record identity is the original input index. Two serial passes supply
// an oracle independent of counts, chunk boundaries and prefix sums.
#[kani::proof]
#[kani::unwind(6)]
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
    let locals = counts[0].1 + counts[1].1;
    let total = counts[0].0 + counts[1].0;
    let mut rows = [None; 4];
    {
        let mut parts = partition_rows(&mut rows[..total], &counts, locals);
        let first = parts.next().unwrap();
        chunks.scatter(1, parts.next().unwrap(), |row, _| Some(row));
        chunks.scatter(0, first, |row, _| Some(row));
    }
    let mut symbols = [None; 4];
    let mut origins = [None; 4];
    if keep {
        for n in 0..total {
            let id = *rows[n].unwrap();
            symbols[n] = Some((id, n < locals));
            origins[n] = Some(id);
        }
    } else {
        let mut parts = partition_rows(&mut symbols[..total], &counts, locals);
        for c in 0..2 {
            chunks.scatter(c, parts.next().unwrap(), |&id, local| Some((id, local)));
        }
    }
    let mut len = 0;
    for want in [true, false] {
        for i in order {
            if present[i] && local[i] == want {
                assert!(symbols[len] == Some((i, want)));
                assert!(origins[len] == keep.then_some(i));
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
    kani::cover!(!keep && len == 3 && locals == 1, "one skip");
}
