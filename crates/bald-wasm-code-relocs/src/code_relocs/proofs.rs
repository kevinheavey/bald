#[kani::proof]
#[kani::unwind(15)]
fn bounded_index_matches_scan() {
    let offsets = kani::any::<[u8; 3]>().map(usize::from);
    let widths = kani::any::<[u8; 3]>().map(|w| usize::from(w % 10) + 1);
    let distinct = offsets[0] != offsets[1] && offsets[1] != offsets[2] && offsets[0] != offsets[2];
    let start = usize::from(kani::any::<u8>());
    let end = start + 1 + usize::from(kani::any::<u8>() % 5);
    if !distinct {
        assert!(!super::use_index(129, 128));
        return;
    }
    assert!(super::use_index(129, 129));
    let got = super::indexed_overlap(start, end, |at| offsets.iter().position(|&x| x == at).map(|i| widths[i]));
    let expected = (0..3).any(|i| offsets[i] < end && offsets[i] + widths[i] > start);
    assert_eq!(got, expected);
    kani::cover!(
        offsets[0] + 9 == start && widths[0] == 10 && offsets[1] >= end && offsets[2] >= end,
        "last lookback byte"
    );
}
