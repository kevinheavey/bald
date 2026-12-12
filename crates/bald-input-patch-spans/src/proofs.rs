use super::PatchWindow;
#[kani::proof]
#[kani::unwind(4)]
fn exact_gap_destinations() {
    // Two protected spans separated by one byte, with all three gaps.
    let (a, b, c, d) = (1usize, 3usize, 4usize, 7usize);
    let [e, f, g, h] = kani::any::<[usize; 4]>();
    kani::assume(e < f && f <= g && g < h && h <= 8);
    let windows = [PatchWindow { start: a, end: b }, PatchWindow { start: c, end: d }];
    let deletions = [(e as u32, (f - e) as u32), (g as u32, (h - g) as u32)];
    let inside = |x, y| a <= x && y <= b || c <= x && y <= d;
    let result = super::gap_copies(&windows, &deletions, 8);
    assert_eq!(result.is_some(), inside(e, f) && inside(g, h));
    if let Some(copies) = result {
        let mut removed = 0;
        assert_eq!(copies.len(), 3);
        for i in 0..3 {
            let (start, end) = [(0, a), (b, c), (d, 8)][i];
            let gap = &copies[i];
            assert_eq!((gap.input_start, gap.input_end), (start, end));
            if i == 1 {
                removed = usize::from(e < b) * (f - e) + usize::from(g < b) * (h - g);
            }
            if i == 2 {
                removed = f - e + (h - g);
            }
            assert_eq!(gap.output_start, start - removed);
        }
        kani::cover!(f <= b && g >= c, "one deletion per span");
        kani::cover!(e >= c, "both deletions in second span");
    }
}
#[kani::proof]
#[kani::unwind(4)]
fn canonical_union() {
    let ranges = kani::any::<[(u8, u8); 3]>().map(|(a, b)| (usize::from(a), usize::from(b)));
    let x = usize::from(kani::any::<u8>());
    let mut last = 0;
    let mut expected = false;
    for (a, b) in ranges {
        kani::assume(last <= a && a < b && b <= 16);
        last = a;
        expected |= a <= x && x < b;
    }
    let merged = super::merged_windows(ranges.to_vec());
    let mut hits = 0;
    for (i, w) in merged.iter().enumerate() {
        assert!(w.start < w.end && w.end <= 16);
        if i > 0 {
            assert!(merged[i - 1].end < w.start);
        }
        hits += i32::from(w.start <= x && x < w.end);
    }
    assert_eq!(hits, i32::from(expected));
    // A strictly separated input is already canonical.
    if ranges[0].1 < ranges[1].0 && ranges[1].1 < ranges[2].0 {
        assert_eq!(merged.len(), 3);
        let i: usize = kani::any();
        kani::assume(i < 3);
        assert_eq!((merged[i].start, merged[i].end), ranges[i]);
    }
    kani::cover!(merged.len() == 1 && ranges[0].1 == ranges[1].0, "touching chain");
}
#[kani::proof]
#[kani::unwind(5)]
fn nested_regular_views() {
    let [n, l, r, a, b, i, first, step, threshold] = kani::any::<[usize; 9]>();
    kani::assume(step <= 255 && first <= 255 && i <= 5);
    let width = if kani::any() { 4 } else { 8 };
    kani::assume(n > 0 && n <= 5 && l <= r && r <= n && a <= b && b <= r - l && step >= width);
    let view = super::union::RegularWindows::with_width(first, step, n, width, usize::MAX)
        .unwrap()
        .view()
        .slice(l..r)
        .slice(a..b);
    assert_eq!(view.len(), b - a);
    let window = |index: usize| {
        let start = first + (l + a + index) * step;
        PatchWindow { start, end: start + width }
    };
    assert_eq!(
        view.get(i).map(|w| (w.start, w.end)),
        (i < b - a).then(|| {
            let w = window(i);
            (w.start, w.end)
        })
    );
    let split = view.partition_point(|w| w.end <= threshold);
    assert!(split <= b - a);
    if split > 0 {
        assert!(window(split - 1).end <= threshold);
    }
    if split < b - a {
        assert!(window(split).end > threshold);
    }
    kani::cover!(width == 4 && l > 0 && a > 0 && split > 0 && split < b - a, "interior split in nested narrow view");
}

// Two windows leave at most three nonempty gaps. Supply just that
// storage to the real generator and check its allocation and every push.
mod bounded_gaps {
    use super::PatchWindow;
    use crate::GapCopy;

    pub(super) struct Vec<T> {
        data: [T; 3],
        len: usize,
    }
    impl Vec<GapCopy> {
        fn with_capacity(n: usize) -> Self {
            assert!(n == 3);
            Self { data: [GapCopy { input_start: 0, input_end: 0, output_start: 0 }; 3], len: 0 }
        }
        fn push(&mut self, gap: GapCopy) {
            self.data[self.len] = gap;
            self.len += 1;
        }
    }
    impl<T> std::ops::Deref for Vec<T> {
        type Target = [T];
        fn deref(&self) -> &[T] {
            &self.data[..self.len]
        }
    }

    include!("gaps.rs");
}

// Two separated protected windows. Every deletion has positive length and
// the caller supplies disjoint deletions sorted by input position.
#[kani::proof]
#[kani::unwind(4)]
fn variable_gaps_follow_the_rank_of_surviving_bytes() {
    let [a, b, c, d, e, f, g, h] = kani::any::<[u8; 8]>();
    kani::assume(a < b && b < c && c < d && d <= 8);
    let windows = [PatchWindow { start: a.into(), end: b.into() }, PatchWindow { start: c.into(), end: d.into() }];
    let count = kani::any_where(|n: &usize| *n <= 2);
    // Empty intervals stand for the absent rows in the independent rank
    // calculation. Only the actual nonempty rows go to the implementation.
    kani::assume(if count == 0 { e == 0 && f == 0 } else { e < f && f <= 8 });
    kani::assume(if count < 2 { g == 8 && h == 8 } else { f <= g && g < h && h <= 8 });
    let deletions = [(e.into(), (f - e).into()), (g.into(), (h - g).into())];
    let inside = |x, y| a <= x && y <= b || c <= x && y <= d;
    let valid = count == 0 || inside(e, f) && (count == 1 || inside(g, h));
    let result = bounded_gaps::gap_copies(&windows, &deletions[..count], 8);
    assert!(result.is_some() == valid);
    kani::cover!(count == 1 && a <= e && e < b && b < f && f <= c, "deletion crosses into the middle gap");
    let Some(copies) = result else { return };
    let witness = kani::any_where(|x: &u8| *x < 8);
    // Subtract the intersections of the two deletion intervals with
    // [0, witness). This is independent of the production cursor.
    let rank = witness - witness.min(f).saturating_sub(e) - witness.min(h).saturating_sub(g);
    let check = |gap: &super::GapCopy, lo: u8, hi: u8| {
        assert!(gap.input_start == usize::from(lo) && gap.input_end == usize::from(hi));
        if lo <= witness && witness < hi {
            assert!(gap.output_start + usize::from(witness - lo) == usize::from(rank));
        }
    };
    let middle = usize::from(a > 0);
    assert!(copies.len() == middle + 1 + usize::from(d < 8));
    if a > 0 {
        check(&copies[0], 0, a);
    }
    check(&copies[middle], b, c);
    if d < 8 {
        check(&copies[middle + 1], d, 8);
    }
    kani::cover!(a == 0 && d == 8 && count == 0, "only the middle gap");
    kani::cover!(a > 0 && d < 8 && count == 2 && d <= witness, "both deletions shift the final gap");
}
