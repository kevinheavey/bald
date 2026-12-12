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
