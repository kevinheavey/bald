fn call_form(removed: u32) -> super::ShortCall {
    match removed {
        4 => super::ShortCall::Jal,
        6 => super::ShortCall::CompressedJump,
        _ => unreachable!(),
    }
}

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

// The last call is the sixth of nine logged deletions. Restoration shifts
// the three later cuts, whose offsets must stay in instruction order.
fn restore_in_long_log() {
    let mut cuts = super::Cuts { ranges: Vec::with_capacity(10), ..Default::default() };
    let shrink = || if kani::any() { 4u32 } else { 6 };
    let (a, b, c) = (shrink(), shrink(), shrink());
    cuts.shorten_call(0, call_form(a));
    cuts.shorten_call(8, call_form(b));
    cuts.delete_instruction(16);
    cuts.delete_instruction(20);
    cuts.delete_instruction(24);
    cuts.shorten_call(28, call_form(c));
    cuts.delete_instruction(36);
    cuts.delete_instruction(40);
    cuts.delete_instruction(44);

    // Fifty input bytes leave 26 - a - b - c live. Pick a base that
    // places the padding at 18, requiring six bytes with only four marked.
    let base = u64::from(a + b + c - 8);
    let accepted = cuts.align(base, 50, 54, 8).is_ok();
    assert!(accepted && cuts.prefix.last_call.is_none());
    let keep = 6 - c;
    assert!(cuts.ranges.len() == 9);
    assert_eq!(cuts.ranges[0], (8 - a, a));
    assert_eq!(cuts.ranges[1], (16 - b, b));
    assert!(matches!(&cuts.ranges[2..5], [(16, 4), (20, 4), (24, 4)]));
    assert!(matches!(&cuts.ranges[5..8], [(36, 4), (40, 4), (44, 4)]));
    assert_eq!(cuts.ranges[8], (50 + keep, 4 - keep));
    assert_eq!(base + 54 - cuts.prefix.deleted, 24);
    kani::cover!(accepted && c == 6, "compressed call restored before three later deletions");
}

// Three eight-byte calls were shortened to jal or c.j. An unrelated
// instruction deletion may follow them, even into the marked padding.
#[kani::proof]
#[kani::unwind(3)]
fn alignment_restores_only_the_last_shortened_call() {
    if kani::any() {
        return restore_in_long_log();
    }
    let mut cuts = super::Cuts { ranges: Vec::with_capacity(5), ..Default::default() };
    let shrink = || if kani::any() { 4u32 } else { 6 };
    let (a, b, c) = (shrink(), shrink(), shrink());
    cuts.shorten_call(0, call_form(a));
    cuts.shorten_call(8, call_form(b));
    cuts.shorten_call(16, call_form(c));
    let other: bool = kani::any();
    if other {
        cuts.delete_instruction(24);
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
    assert!(cuts.prefix.last_call.is_none());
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
        assert_eq!(base + end - cuts.prefix.deleted, expected + keep);
        assert!((base + end - cuts.prefix.deleted).is_multiple_of(boundary));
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

// The consumed prefix has 'count' disjoint, nonempty cuts. 'pending'
// identifies the most recent eligible call and the size of its cut.
// The log supplies that size on removal. X49 checks the Vec operations.
struct History {
    count: usize,
    live: u64,
    pending: Option<(usize, u32)>,
}

impl History {
    fn describes(&self, cuts: &super::CutPrefix, end: u64) -> bool {
        self.live <= end
            && cuts.deleted == end - self.live
            && self.count as u64 <= cuts.deleted
            && (self.count != 0 || cuts.deleted == 0)
            && cuts.last_call == self.pending.map(|(i, _)| i)
            && self.pending.is_none_or(|(i, width)| {
                i < self.count
                    && matches!(width, 4 | 6)
                    && self.count as u64 - 1 + u64::from(width) <= cuts.deleted
                    && (self.count != 1 || cuts.deleted == u64::from(width))
            })
    }
}

fn prefix_at(end: u64) -> (History, super::CutPrefix) {
    let last_call = kani::any::<Option<usize>>();
    let pending = last_call.map(|i| (i, if kani::any() { 4 } else { 6 }));
    let history = History { count: kani::any(), live: kani::any(), pending };
    let cuts = super::CutPrefix { deleted: kani::any(), last_call };
    kani::assume(history.describes(&cuts, end));
    (history, cuts)
}

#[kani::proof]
fn instruction_cuts_preserve_the_live_prefix_and_latest_call() {
    let empty = History { count: 0, live: 0, pending: None };
    assert!(empty.describes(&super::CutPrefix::default(), 0));

    let site: u32 = kani::any();
    let (mut history, mut cuts) = prefix_at(u64::from(site));
    let was_pending = history.pending.is_some();
    let call: bool = kani::any();
    let bytes = if call { 8 } else { 4 };
    kani::assume(site <= u32::MAX - bytes);
    let retained = if !call {
        0
    } else if kani::any() {
        2
    } else {
        4
    };
    let removed = bytes - retained;
    let range = if call {
        history.pending = Some((history.count, removed));
        cuts.shorten_call(history.count, site, call_form(removed))
    } else {
        cuts.delete(site, 4)
    };
    assert_eq!(range, (site + retained, removed));
    history.count += 1;
    history.live += u64::from(retained);
    let end = u64::from(site + bytes);
    assert!(history.describes(&cuts, end));
    kani::cover!(history.count == 1 && call, "first call");
    kani::cover!(
        history.count > 65536 && was_pending && call && retained == 2,
        "later compressed tail supersedes a call"
    );
    kani::cover!(was_pending && !call && end == u64::from(u32::MAX), "last non-call preserves the candidate");
}

// Alignment consumes the candidate even when there is no trim. Retaining
// the invariant here lets the next group of calls start at the new end.
#[kani::proof]
fn alignment_closes_any_cut_prefix_at_the_next_boundary() {
    let base: u64 = kani::any();
    let off = u64::from(kani::any::<u32>());
    let end = u64::from(kani::any::<u32>());
    let previous_end = u64::from(kani::any::<u32>());
    let consumed = previous_end.max(end);
    kani::assume(off <= end && base <= u64::MAX - consumed);
    let shift: u8 = kani::any();
    kani::assume(shift <= 32);
    let boundary = 1u64 << shift;
    kani::assume(end - off < boundary);
    let start = previous_end.max(off);
    let (mut history, mut cuts) = prefix_at(start);
    kani::assume(history.count > 0 || previous_end == 0);
    let available = consumed - start;
    // Measure the distance from the preceding boundary. An aligned
    // address needs no padding, even if it is the last multiple in u64.
    let pad = |address: u64| {
        let offset = address & (boundary - 1);
        if offset == 0 { 0 } else { boundary - offset }
    };
    let first = pad(base + history.live);
    let candidate = history.pending.take();
    let restore = candidate.filter(|_| first > available && previous_end <= off);
    let mut undone = None;
    let result = cuts.align(base, off, end, boundary, previous_end, |i| {
        undone = Some(i);
        candidate.unwrap().1
    });
    assert!(undone == restore.map(|(i, _)| i));
    if let Some((_, width)) = restore {
        history.count -= 1;
        history.live += u64::from(width);
    }
    let keep = pad(base + history.live);
    assert!(result.is_ok() == (keep <= available));
    assert!(cuts.last_call.is_none());
    if let Ok(trim) = result {
        if keep < available {
            assert_eq!(trim, Some(((start + keep) as u32, (available - keep) as u32)));
            history.count += 1;
        } else {
            assert!(trim.is_none());
        }
        history.live += keep;
        assert!(history.describes(&cuts, consumed));
        assert_eq!(base + consumed - cuts.deleted, base + history.live);
    }
    kani::cover!(restore.is_some() && result.is_ok() && history.count > 65536, "restore in a long prefix");
    kani::cover!(restore.is_some() && result.is_err(), "restoration still insufficient");
    kani::cover!(candidate.is_some() && previous_end > off && first > available, "clipped run blocks restoration");
    kani::cover!(candidate.is_some() && first == available && first != 0, "exact fit retires the candidate");
    kani::cover!(shift == 32 && result.is_ok(), "largest alignment");
}
