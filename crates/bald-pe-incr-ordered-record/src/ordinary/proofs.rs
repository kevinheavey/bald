#[kani::proof]
#[kani::unwind(4)]
fn maximal_consecutive_runs() {
    let row = |start: u64| {
        let out = u32::from(kani::any::<bool>());
        let obj = u32::from(kani::any::<bool>());
        (out, start, start + 1 + u64::from(kani::any::<u8>()), obj, kani::any::<bool>())
    };
    let rows = [row(0), row(70), row(140)];
    let [a, b, c] = rows;
    kani::assume(a.0 <= b.0 && b.0 <= c.0);
    let same = |x: super::super::Run, y: super::super::Run| (x.0, x.3, x.4) == (y.0, y.3, y.4);
    let ab = same(a, b) && a.2 >= 6;
    let bc = same(b, c) && (b.2 >= 76 || ab && a.2 >= 76);
    let (next, owner, (packed, start, len)) = super::next_run(&rows, 0);
    let expected = if ab { if bc { 3 } else { 2 } } else { 1 };
    assert_eq!(next, expected);
    assert_eq!(owner, a.3);
    assert_eq!(packed & !super::FIXED_RUN, a.0);
    assert_eq!(packed & super::FIXED_RUN != 0, a.4);
    assert_eq!(start, a.1);
    let end = if next == 3 {
        a.2.max(b.2).max(c.2)
    } else if next == 2 {
        a.2.max(b.2)
    } else {
        a.2
    };
    assert_eq!(start + len, end);
    kani::cover!(ab && bc && b.2 < 76, "long first range bridges the third");
    kani::cover!(a.2 == 6 && ab, "64 byte gap");
}

// Keep the actual fold, including the selected owner and push order.
// A checked stack buffer substitutes for each owner's growable Vec.
#[derive(Default)]
struct Buffer {
    rows: [(u32, u64, u64); 4],
    len: usize,
}

impl Buffer {
    fn push(&mut self, row: (u32, u64, u64)) {
        self.rows[self.len] = row;
        self.len += 1;
    }
}

fn fold(all: &[super::super::Run], stops: [usize; 4]) -> [Buffer; 2] {
    // Check the cut itself, including chains containing redundant ranges.
    let next_run = |all: &[super::super::Run], i: usize| {
        let (next, owner, row) = super::next_run(all, i);
        assert!(next == stops[i] && owner == all[i].3);
        (next, owner, row)
    };
    let mut runs = [Buffer::default(), Buffer::default()];
    include!("fold.rs")
}

#[kani::proof]
#[kani::unwind(5)]
fn every_ordered_cut_is_maximal() {
    type Run = super::super::Run;
    let rows: [Run; 4] = std::array::from_fn(|_| {
        let start = u64::from(kani::any::<u16>());
        let end = start + 1 + u64::from(kani::any::<u8>());
        (u32::from(kani::any::<bool>()), start, end, u32::from(kani::any::<bool>()), kani::any::<bool>())
    });
    let [a, b, c, d] = rows;
    let key = |r: Run| (r.0, r.1);
    kani::assume(key(a) <= key(b) && key(b) <= key(c) && key(c) <= key(d));

    // An edge to any earlier range of the same unbroken chain
    // suffices, including a range which encloses its successor.
    let same = |x: Run, y: Run| (x.0, x.3, x.4) == (y.0, y.3, y.4);
    let edge = |x: Run, y: Run| y.1.saturating_sub(x.2) <= 64;
    let ab = same(a, b) && edge(a, b);
    let bc = same(b, c) && (edge(b, c) || ab && edge(a, c));
    let cd = same(c, d) && (edge(c, d) || bc && edge(b, d) || bc && ab && edge(a, d));
    let starts = [true, !ab, !bc, !cd];
    // Compute the maximal extent of each suffix from right to left.
    let end_c = if cd { c.2.max(d.2) } else { c.2 };
    let end_b = if bc { b.2.max(end_c) } else { b.2 };
    let end_a = if ab { a.2.max(end_b) } else { a.2 };
    let ends = [end_a, end_b, end_c, d.2];
    let stop_c = if cd { 4 } else { 3 };
    let stop_b = if bc { stop_c } else { 2 };
    let stop_a = if ab { stop_b } else { 1 };
    let result = fold(&rows, [stop_a, stop_b, stop_c, 4]);
    let mut counts = [0usize; 2];
    for i in 0..4 {
        if starts[i] {
            let first = rows[i];
            let k = first.3 as usize;
            assert!(counts[k] < result[k].len);
            let run = result[k].rows[counts[k]];
            assert!(run.0 & !super::FIXED_RUN == first.0);
            assert!((run.0 & super::FIXED_RUN != 0) == first.4);
            assert!(run.1 == first.1 && run.2 == ends[i] - first.1);
            counts[k] += 1;
        }
    }
    assert!(result[0].len == counts[0] && result[1].len == counts[1]);
    let nested = ab && b.2 < a.2 && same(b, c);
    kani::cover!(nested && c.1 == a.2 + 64 && bc && cd, "64 bytes beyond enclosing range joins");
    kani::cover!(nested && c.1 == a.2 + 65 && !bc && cd, "65 bytes splits off a second chain");
    kani::cover!(counts[0] == 2 && counts[1] == 2, "four cuts across both owners");
}
