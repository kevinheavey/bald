#![forbid(unsafe_code)]

use bald_validate_merge::prior::{Span, classify};

#[test]
fn an_old_copy_cannot_swallow_the_identical_start_of_a_longer_live_section() {
    let old = b"a\0";
    let live = b"a\0b\0";
    assert_eq!(classify(old, live, b"a\0b\0c\0"), Span::CheckLive);
    assert_eq!(classify(old, live, b"a\0c\0"), Span::Inactive(2));
    assert_eq!(classify(old, live, b"a"), Span::Corrupt);
    assert_eq!(classify(old, live, b"x\0"), Span::Corrupt);
    assert_eq!(classify(live, old, live), Span::CheckLive);
    assert_eq!(classify(b"", live, b""), Span::CheckLive);
}
