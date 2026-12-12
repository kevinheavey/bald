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
