use super::plan_append;

// Track an arbitrary destination in the new suffix. The six possible
// source bytes have distinct, nonzero labels so every mix-up is visible.
#[kani::proof]
#[kani::unwind(4)]
fn three_pieces_tile_the_suffix_or_decline() {
    const PREFIX: usize = 2;
    const END: usize = 10;
    let file = usize::from(kani::any::<u8>() & 3);
    let probe = usize::from(kani::any::<u8>() & 7);
    let starts = kani::any::<[u8; 3]>().map(|v| usize::from(v & 15));
    kani::assume(starts[0] <= starts[1] && starts[1] <= starts[2]);
    let sizes = kani::any::<[u8; 3]>().map(|v| usize::from(v % 3));
    let pieces = [(starts[0], &[1, 2][..sizes[0]]), (starts[1], &[3, 4][..sizes[1]]), (starts[2], &[5, 6][..sizes[2]])];
    let mut source = 0;
    let mut fits = true;
    let mut overlap = false;
    let position = file + PREFIX + probe;
    for i in 0..3 {
        if sizes[i] == 0 {
            continue;
        }
        let end = starts[i] + sizes[i];
        fits &= starts[i] >= file + PREFIX && end <= file + END;
        for j in 0..i {
            overlap |= sizes[j] != 0 && starts[j] + sizes[j] > starts[i];
        }
        if (starts[i]..end).contains(&position) {
            source = (2 * i + 1 + position - starts[i]) as u8;
        }
    }
    let mut hits = 0;
    let mut actual = 0;
    let mut bounded = true;
    let accepted = plan_append(PREFIX, file, &pieces, END, |at, bytes, len| {
        bounded &= at + len <= END - PREFIX;
        if let Some(slice) = bytes {
            assert_eq!(slice.len(), len);
        }
        if (at..at + len).contains(&probe) {
            hits += 1;
            actual = bytes.map_or(0, |s| s[probe - at]);
        }
    });
    assert_eq!(accepted, fits && !overlap);
    if accepted {
        assert!(bounded && hits == 1);
        assert_eq!(source, actual);
    }
    kani::cover!(
        accepted && file > 0 && sizes[0] == 2 && sizes[1] == 2 && sizes[2] == 2 && probe == 7 && actual == 0,
        "final padding"
    );
    kani::cover!(accepted && sizes[1] == 0 && actual == 6, "empty middle piece");
    kani::cover!(fits && overlap && !accepted, "overlap");
    kani::cover!(!accepted && starts[0] < file && sizes[0] > 0, "before file base");
}
