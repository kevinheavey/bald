use super::{InputSectionRef, OutputSectionId};
#[kani::proof]
#[kani::unwind(9)]
fn skipping_passes_preserves_tuple_order() {
    let bits: [u8; 3] = kani::any();
    let same: u64 = kani::any::<u64>() & 0x00ff_ffff_ffff_ff00;
    let row = |i: usize| {
        let b = bits[i];
        let key = same | u64::from(b & 3) | (u64::from((b >> 2) & 3) << 56);
        let output = OutputSectionId::from_u32(u32::from(b >> 4) << 24);
        (InputSectionRef::from_indices_unchecked(i, 0), output, key)
    };
    let original = [row(0), row(1), row(2)];
    let mut rows = original.to_vec();
    let mut scratch = original.to_vec();
    let mut passes = 0;
    super::sort_bytes(&mut rows, &mut scratch, |src, dst, output, shift| {
        passes += 1;
        // Model only the stable byte sorter, leaving pass selection and
        // scratch-buffer swaps to the production implementation.
        let digit = |i: usize| if output { (src[i].1.get() >> shift) as u8 } else { (src[i].2 >> shift) as u8 };
        for i in 0..3 {
            let mut rank = 0;
            for j in 0..3 {
                rank += usize::from((digit(j), j) < (digit(i), i));
            }
            dst[rank] = src[i];
        }
    });
    let key = |i: usize| (original[i].1.get(), original[i].2, i);
    for i in 0..3 {
        let mut rank = 0;
        for j in 0..3 {
            rank += usize::from(key(j) < key(i));
        }
        assert_eq!(rows[rank], original[i]);
    }
    kani::cover!(passes == 0, "invariant keys");
    kani::cover!(passes == 2, "even swaps");
    kani::cover!(passes == 3, "odd swaps");
}
