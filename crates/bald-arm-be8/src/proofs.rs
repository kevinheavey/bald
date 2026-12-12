#[kani::proof]
#[kani::unwind(3)]
fn instruction_ranges_are_disjoint_and_reversible() {
    let a = if kani::any() { 2 } else { 4 };
    let b = if kani::any() { 2 } else { 4 };
    let end = 4;
    let start = 12;
    let original: [u8; 16] = kani::any();
    let mut image = original;
    let i = usize::from(kani::any::<u8>() & 15);
    for pass in 0..2 {
        // Model the independent workers by their per-word byte permutation.
        let pieces = super::split_code(&mut image, vec![(0, end, a), (start, 16, b)]);
        assert_eq!(pieces.len(), 2);
        for (bytes, width) in pieces {
            for word in bytes.chunks_exact_mut(width) {
                word.reverse();
            }
        }
        let mask = if i < end {
            a - 1
        } else if i >= start {
            b - 1
        } else {
            0
        };
        assert_eq!(image[i], original[if pass == 0 { i ^ mask } else { i }]);
    }
    kani::cover!(a != b && i >= end && i < start, "gap between different instruction sets");
}
