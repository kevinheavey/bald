use bald_layout_script_types::header_align;

#[test]
fn subalign_replaces_natural_alignment_and_never_returns_zero() {
    assert_eq!(header_align(0, None), 1);
    assert_eq!(header_align(16, Some(0)), 1);
    for natural in [1, 16, 128] {
        assert_eq!(header_align(natural, None), natural);
        for requested in [1, 4, 16, 256] {
            assert_eq!(header_align(natural, Some(requested)), requested);
        }
    }
}
