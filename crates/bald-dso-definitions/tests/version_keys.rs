use bald_dso_definitions::is_version_lookup_key;

#[test]
fn lookup_keys_require_the_actual_version_suffix() {
    let version = Some(b"CURRENT".as_slice());
    assert!(is_version_lookup_key(b"f@CURRENT", version));
    assert!(is_version_lookup_key(b"f@part@CURRENT", version));
    assert!(!is_version_lookup_key(b"f@CURRENT", None));
    assert!(!is_version_lookup_key(b"f@OTHER", version));
    assert!(!is_version_lookup_key(b"f@NOT_CURRENT", version));
    assert!(!is_version_lookup_key(b"CURRENT", version));
}
