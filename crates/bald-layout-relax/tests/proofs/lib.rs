#[kani::proof]
#[kani::unwind(3)]
fn dense_halfword_keys() {
    let base = u64::MAX - 3;
    let mut labels = super::DenseRange::with_bounds(base / 2, base / 2 + 1, 2).unwrap();
    let a = 0;
    let b = if kani::any() { 0 } else { 2 };
    let remove = u64::from(kani::any::<u8>() & 3);
    let query = u64::from(kani::any::<u8>() & 3);
    assert!(super::insert_halfword(&mut labels, base + a, 1));
    assert_eq!(super::insert_halfword(&mut labels, base + b, 2), a != b);
    if let Some(key) = super::halfword(base + remove) {
        labels.remove(key);
    }
    let want = if remove == query {
        None
    } else if query == a {
        Some(1)
    } else if query == b {
        Some(2)
    } else {
        None
    };
    assert_eq!(super::halfword(base + query).and_then(|key| labels.get(key)).copied(), want);
    kani::cover!(a == b && query == a && remove == a + 1, "odd neighbor at upper edge");
}

// Three eight-byte calls were shortened to jal or c.j. An unrelated
// instruction deletion may follow them, even into the marked padding.
#[kani::proof]
#[kani::unwind(3)]
fn alignment_restores_only_the_last_shortened_call() {
    let mut cuts = super::Cuts { ranges: Vec::with_capacity(5), ..Default::default() };
    let shrink = || if kani::any() { 4u32 } else { 6 };
    let (a, b, c) = (shrink(), shrink(), shrink());
    cuts.shorten_call(0, a);
    cuts.shorten_call(8, b);
    cuts.shorten_call(16, c);
    let other: bool = kani::any();
    if other {
        cuts.delete(24, 4);
    }
    let base = 2 * u64::from(kani::any::<u8>());
    let off = if kani::any() { 30 } else { 26 };
    let (marked, boundary) = if kani::any() { (4, 8) } else { (8, 16) };
    let end = off + marked;
    let align = super::padding_alignment(marked as i64, off, end).unwrap();
    let accepted = cuts.align(base, off, end, align).is_ok();

    // Compute the next boundary from the surviving instruction lengths,
    // first with all calls shortened, then with the last kept at full size.
    let clipped = other && off == 26;
    let available = if clipped { marked - 2 } else { marked };
    let pad = |at: u64| at.next_multiple_of(boundary) - at;
    let prefix = u64::from(16 - a - b);
    let gap = if other { off.saturating_sub(28) } else { off - 24 };
    let intact = base + prefix + 8 + gap;
    let short = pad(intact - u64::from(c));
    let restore = short > available && !clipped;
    let keep = if restore { pad(intact) } else { short };
    assert!(accepted == (keep <= available));
    assert!(cuts.last_call.is_none());
    if accepted {
        assert_eq!(cuts.ranges[0], (8 - a, a));
        assert_eq!(cuts.ranges[1], (16 - b, b));
        let mut next = 2;
        if !restore {
            assert_eq!(cuts.ranges[next], (24 - c, c));
            next += 1;
        }
        if other {
            assert_eq!(cuts.ranges[next], (24, 4));
            next += 1;
        }
        if keep < available {
            assert_eq!(cuts.ranges[next], ((end - available + keep) as u32, (available - keep) as u32));
            next += 1;
        }
        assert_eq!(cuts.ranges.len(), next);
        let expected = if restore { intact } else { intact - u64::from(c) };
        assert_eq!(base + end - cuts.deleted, expected + keep);
        assert!((base + end - cuts.deleted).is_multiple_of(boundary));
    }
    kani::cover!(
        a == 4 && b == 4 && c == 4 && !other && off == 30 && base == 0 && marked == 4 && accepted,
        "six bytes needed with four marked"
    );
    kani::cover!(restore && c == 6 && accepted, "compressed tail restored");
    kani::cover!(restore && other && accepted, "later non-call deletion survives");
    kani::cover!(restore && !accepted, "restoration still falls short");
    kani::cover!(clipped && !accepted, "overlap prevents restoring a call");
    kani::cover!(!restore && accepted && keep == available, "all calls stay short at exact fit");
}
