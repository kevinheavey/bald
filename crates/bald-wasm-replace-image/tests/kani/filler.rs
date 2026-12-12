#[kani::proof]
#[kani::unwind(4)]
fn best_fit_conserves_holes() {
    let lengths: [u8; 3] = kani::any();
    let mut holes = super::Holes(Vec::with_capacity(3));
    for i in 0..3 {
        holes.0.push((i * 64, 17 + usize::from(lengths[i] & 31), 5, 8));
    }
    for req in kani::any::<[u8; 2]>() {
        let len = 1 + usize::from(req & 31);
        let mut before = [(0, 0); 3];
        let mut best = None;
        for (i, &(at, n, ..)) in holes.0.iter().enumerate() {
            before[i] = (at, n);
            if let Some(left) = n.checked_sub(len)
                && (left == 0 || left >= 17)
                && best.is_none_or(|(_, m)| n < m)
            {
                best = Some((at, n));
            }
        }
        let found = holes.take(len);
        assert_eq!(found, best.map(|p| p.0));
        let mut count = 0;
        for (i, (at, n)) in before.into_iter().enumerate() {
            if n == 0 {
                continue;
            }
            let used = if found == Some(at) { len } else { 0 };
            if used < n {
                count += 1;
                assert!(holes.0.contains(&(at + used, n - used, 5, 8)));
                assert!(n - used >= 17);
            }
            if found.is_none() {
                assert_eq!(holes.0[i], (at, n, 5, 8));
            }
        }
        assert_eq!(count, holes.0.len());
        kani::cover!(best.is_some_and(|(_, n)| n == len + 17), "smallest legal remainder");
        kani::cover!(found.is_none() && before[0].1 == len + 16, "short remainder");
    }
}
#[kani::proof]
#[kani::unwind(5)]
fn filler_lengths_match_version() {
    let v = if kani::any() { 4 } else { 5 };
    let len = 16 + usize::from(kani::any::<u8>() & 3);
    let got = super::unit(v, 8, 0, len);
    let header = if v == 4 { 11 } else { 12 };
    assert_eq!(got.is_some(), len >= header + 5);
    if let Some(bytes) = got {
        assert_eq!(bytes.len(), len);
        assert_eq!(bytes[0] as usize + 4, len);
        assert_eq!(bytes[header + 1] as usize + header + 5, len);
    }
}
