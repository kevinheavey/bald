#[kani::proof]
#[kani::unwind(4)]
fn sparse_positions_sort() {
    let [x, y] = kani::any::<[usize; 2]>();
    kani::assume(x < 4 && y < 4 && x != y);
    let pos = |i: usize| (i & 2, i & 1);
    let marked = |i| x == i || y == i;
    let marks = super::RaggedTable {
        starts: Box::new([0, 2, 2, 4]),
        entries: vec![marked(0), marked(1), marked(2), marked(3)],
    };
    let sorted = super::RaggedSet { marks, positions: vec![pos(x), pos(y)] }.into_sorted_positions();
    assert_eq!(sorted.len(), 2);
    assert_eq!(sorted[0], pos(x.min(y)));
    assert_eq!(sorted[1], pos(x.max(y)));
    kani::cover!(x > y, "sparse order reversed");
}
#[kani::proof]
#[kani::unwind(4)]
fn dense_positions_skip_empty_rows() {
    let empty = 2usize;
    let marks = super::RaggedTable { starts: Box::new([0, empty, empty, 4]), entries: vec![true; 4] };
    let pos = |i: usize| if i < empty { (0, i) } else { (2, i - empty) };
    let sorted = super::RaggedSet { marks, positions: vec![pos(3), pos(0), pos(2), pos(1)] }.into_sorted_positions();
    assert_eq!(sorted.len(), 4);
    let i: usize = kani::any();
    kani::assume(i < 4);
    assert_eq!(sorted[i], pos(i));
    kani::cover!(i == 3, "last entry after empty row");
}
