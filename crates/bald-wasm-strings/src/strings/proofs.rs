use super::{PieceIndex, Pieces, Pool, Strings};
#[allow(dead_code, reason = "abstract key lookup for kani::stub")]
fn lookup(_: &PieceIndex, key: (usize, usize)) -> Option<usize> {
    (key == (0, 0)).then_some(0)
}
#[kani::proof]
#[kani::stub(PieceIndex::get, lookup)]
#[kani::unwind(4)]
fn chosen_piece_preserves_displacement() {
    let [a, b, n]: [u8; 3] = kani::any();
    kani::assume(0 < a && a < b && b < n);
    let starts = [0, a, b].map(u64::from);
    let targets = kani::any::<[u32; 3]>().map(u64::from);
    let base = kani::any::<Option<u32>>().map(u64::from);
    let size = u64::from(n);
    let offsets = (0..3).map(|i| (starts[i], targets[i])).collect();
    let strings = Strings {
        pools: vec![Pool { name: String::new(), bytes: vec![], base }],
        index: PieceIndex::Sparse(Default::default()),
        pieces: vec![Pieces { pool: 0, offsets, size }],
    };
    let x: u64 = kani::any();
    let mut expected = None;
    if x <= size {
        for i in 0..3 {
            if starts[i] <= x {
                expected = base.map(|p| p + targets[i] + (x - starts[i]));
            }
        }
    }
    assert_eq!(strings.address((0, 0), x), expected);
    kani::cover!(expected.is_some() && x == size && targets[0] == targets[2], "shared one past end");
}
