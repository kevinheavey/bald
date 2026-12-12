use super::{UnwindEntry, entry_key, keep, merge_prefix};

type Row = (u32, u32, Option<u32>);
fn entry((func_off, encoding, lsda_off): Row) -> UnwindEntry {
    UnwindEntry { func_off, encoding, lsda_off }
}

// Enter after DWARF synthesis. Kept entries are unique and sorted.
// One compare-swap gives the stable sort of the two added entries.
#[kani::proof]
#[kani::unwind(4)]
fn merged_entries_match_fresh_precedence_and_boundaries() {
    let [old, a, b]: [Row; 3] = kani::any();
    let (end, x): (u32, u32) = kani::any();
    let mut pair = [entry(a), entry(b)];
    if entry_key(&pair[1]) < entry_key(&pair[0]) {
        pair.swap(0, 1);
    }
    let mut added = pair.into_iter().peekable();
    let mut previous = None;
    let mut count = 0;
    let mut actual = None;
    let mut emit = |e: UnwindEntry| {
        assert!(previous.is_none_or(|p| p <= e.func_off));
        // finish deduplicates adjacent equal addresses, keeping the first.
        if previous != Some(e.func_off) && e.func_off == x && keep(&e, end) {
            actual = Some((e.encoding, e.lsda_off));
        }
        previous = Some(e.func_off);
        count += 1;
    };
    merge_prefix([entry(old)], &mut added, &mut emit);
    added.for_each(emit);
    assert_eq!(count, 3);
    let mut expected = None;
    for (addr, enc, lsda) in [old, a, b] {
        if addr != x {
            continue;
        }
        if enc != 0 || lsda.is_some() {
            expected = Some((enc, lsda));
            break;
        }
        if addr < end {
            expected = Some((0, None));
        }
    }
    assert_eq!(actual, expected);
    kani::cover!(old == (x, 0, None) && a.0 == x && a.1 != 0, "function replaces a boundary");
    kani::cover!(x == end && old.0 == x && actual.is_none(), "empty sentinel removed");
}
