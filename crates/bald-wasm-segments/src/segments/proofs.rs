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
