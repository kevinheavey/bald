#[kani::proof]
#[kani::unwind(4)]
fn overlap_and_binary_search_agree_on_priority() {
    let rows = kani::any::<[(u8, u8); 3]>().map(|(a, b)| (u64::from(a), u64::from(a) + u64::from(b)));
    let x: u64 = kani::any();
    let mut sorted = [(0, 0, 0); 3];
    let mut n = 0;
    let mut end = None;
    for i in 0..3 {
        let (a, b) = rows[i];
        if a != b {
            sorted[n] = (a, b, i);
            n += 1;
        }
        if b == x {
            end = Some(i);
        }
    }
    for (a, b) in [(0, 1), (1, 2), (0, 1)] {
        if b < n && sorted[b] < sorted[a] {
            sorted.swap(a, b);
        }
    }
    let ranges = &sorted[..n];
    let overlap = ranges.windows(2).any(|pair| pair[1].0 < pair[0].1);
    let hit = super::containing(ranges, overlap, x);
    let expected = rows.iter().position(|&(a, b)| a <= x && x < b);
    assert_eq!(hit, expected);
    let owner = hit.or(end);
    assert_eq!(owner, expected.or_else(|| rows.iter().rposition(|r| r.1 == x)));
    kani::cover!(overlap && hit == Some(0) && sorted[0].2 != 0, "earliest original owner");
    kani::cover!(!overlap && hit.is_some() && end.is_some(), "start wins over preceding end");
    kani::cover!(n < 3 && hit.is_none() && end == Some(2), "end-only owner");
}

use super::Output;
use super::end_insert::BTreeMap;

include!("address.rs");

fn segment(address: u64, size: u32) -> super::Output<'static> {
    super::Output {
        name: String::new(),
        runtime: crate::runtime::Segment { address, size, tls: false, index: None },
        bytes: std::borrow::Cow::Borrowed(&[]),
    }
}

// Keep segment layouts concrete and vary the query over all u64.
// The two nonempty ranges are in reverse start order. The empty
// segment ends inside both, after two inserts at the same later address.
#[kani::proof]
#[kani::unwind(4)]
fn constructed_index_matches_first_owner_then_last_label() {
    let outputs = [segment(1, 2), segment(0, 3), segment(2, 0)];
    let index = AddressIndex::new(&outputs);
    let x = index.ends.probe;
    assert!(index.ends.pairs == [Some((3, 0)), Some((3, 1)), Some((2, 2))]);
    let label = match x {
        2 => Some(2),
        3 => Some(1),
        _ => None,
    };
    assert!(index.ends.get(&x).copied() == label);
    let owner = match x {
        0 => Some(1),
        1..=2 => Some(0),
        _ => None,
    };
    assert!(index.overlap);
    assert!(index.ranges.len() == 2);
    assert!(index.ranges[0] == (0, 3, 1));
    assert!(index.ranges[1] == (1, 3, 0));
    assert!(index.containing(x) == owner);
    let answer = index.containing_or_end(x);
    assert!(answer == if x == 3 { Some(1) } else { owner });
    kani::cover!(x == 2 && answer == Some(0), "earliest input beats the earlier start and empty label");
    kani::cover!(x == 3 && answer == Some(1), "last matching end survives later unrelated label");
    kani::cover!(x > 3 && answer.is_none(), "outside all segments and labels");
    std::mem::forget(index);
    std::mem::forget(outputs);
}

// Adjacent extents take the binary-search path. At their meeting point
// the new owner outranks the old end. The empty segment wins at 5.
#[kani::proof]
#[kani::unwind(4)]
fn constructed_index_prefers_adjacent_start_then_empty_label() {
    let outputs = [segment(0, 2), segment(2, 3), segment(5, 0)];
    let index = AddressIndex::new(&outputs);
    let x = index.ends.probe;
    assert!(index.ends.pairs == [Some((2, 0)), Some((5, 1)), Some((5, 2))]);
    let owner = match x {
        0..=1 => Some(0),
        2..=4 => Some(1),
        _ => None,
    };
    assert!(!index.overlap);
    assert!(index.ranges.len() == 2);
    assert!(index.ranges[0] == (0, 2, 0));
    assert!(index.ranges[1] == (2, 5, 1));
    // The earlier end label must be present even though masked by a new start.
    let label = match x {
        2 => Some(0),
        5 => Some(2),
        _ => None,
    };
    assert!(index.ends.get(&x).copied() == label);
    assert!(index.containing(x) == owner);
    let answer = index.containing_or_end(x);
    assert!(answer == if x == 5 { Some(2) } else { owner });
    kani::cover!(x == 2 && answer == Some(1), "start beats preceding end");
    kani::cover!(x == 5 && answer == Some(2), "empty label at shared end");
    std::mem::forget(index);
    std::mem::forget(outputs);
}

// Removing the empty segment from ranges must not renumber later owners.
#[kani::proof]
#[kani::unwind(4)]
fn constructed_index_keeps_original_owner_after_empty_gap() {
    let outputs = [segment(0, 1), segment(1, 0), segment(3, 1)];
    let index = AddressIndex::new(&outputs);
    let x = index.ends.probe;
    assert!(index.ends.pairs == [Some((1, 0)), Some((1, 1)), Some((4, 2))]);
    assert!(!index.overlap);
    assert!(index.ranges.len() == 2);
    assert!(index.ranges[0] == (0, 1, 0));
    assert!(index.ranges[1] == (3, 4, 2));
    let owner = match x {
        0 => Some(0),
        3 => Some(2),
        _ => None,
    };
    let label = match x {
        1 => Some(1),
        4 => Some(2),
        _ => None,
    };
    assert!(index.ends.get(&x).copied() == label);
    assert!(index.containing(x) == owner);
    let answer = index.containing_or_end(x);
    assert!(answer == owner.or(label));
    kani::cover!(x == 1 && answer == Some(1), "empty label survives later unrelated segment");
    kani::cover!(x == 2 && answer.is_none(), "gap without a label");
    kani::cover!(x == 4 && answer == Some(2), "original owner after empty segment");
    std::mem::forget(index);
    std::mem::forget(outputs);
}
