use super::{copy_partial, write_chunks};

// Two resident four-byte pages. Compare each write against the last
// value supplied for an arbitrary byte of a flat image.
#[kani::proof]
#[kani::unwind(3)]
fn writes_across_pages_are_ordered_and_out_of_bounds_writes_are_atomic() {
    let mut pages: [u8; 8] = kani::any();
    let probe = kani::any_where(|&n: &usize| n < 8);
    let mut expected = pages[probe];
    let (first, second): (u64, u64) = kani::any();
    for at in [first, second] {
        let bytes: [u8; 3] = kani::any();
        let result = write_chunks::<4>(at, 3, 8, |offset, index, within, done, count| {
            assert_eq!(offset, index * 4 + within as u64);
            let base = index as usize * 4;
            let copied = copy_partial(&mut pages[base..base + 4], within, &bytes[done..]);
            assert_eq!(copied, count);
            Some(copied)
        });
        assert_eq!(result.is_some(), at <= 5);
        if at <= 5 && (at as usize..at as usize + 3).contains(&probe) {
            expected = bytes[probe - at as usize];
        }
        assert_eq!(pages[probe], expected);
    }
    kani::cover!(first == 2 && second == 3 && probe == 4, "both writes cross and replace the same byte");
    kani::cover!(first <= 5 && second == u64::MAX, "overflow leaves earlier bytes intact");
}
