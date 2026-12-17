//! Exercise name scanning and hashing beside inaccessible Linux pages.
#![cfg(target_os = "linux")]

use bald_input_name::{NameHashContext, c_str, c_str_hash2, find_nul, name_confirm};

#[test]
fn terminated_and_unterminated_names_stop_at_the_mapping_boundary() {
    let mut pages = bald_test_support_base::guard_pages::GuardedPages::new(2);
    let bytes = pages.bytes();
    let end = bytes.len();
    let context = NameHashContext::default();
    let keys = context.keys();
    bytes.fill(b'x');
    for terminated in [true, false] {
        bytes[end - 1] = if terminated { 0 } else { b'x' };
        for len in 0..=end {
            let suffix = &bytes[end - len..];
            let expected = if terminated && len > 0 { len - 1 } else { len };
            assert_eq!(c_str(suffix, 0), &suffix[..expected]);
            assert_eq!(find_nul(suffix), (expected < len).then_some(expected));
            if len <= 1024 || len.is_multiple_of(4096) || len == end {
                let (name, _, confirm) = c_str_hash2(keys, suffix, 0);
                assert_eq!(name, &suffix[..expected]);
                assert_eq!(confirm, name_confirm(keys, name));
            }
        }
    }
}
