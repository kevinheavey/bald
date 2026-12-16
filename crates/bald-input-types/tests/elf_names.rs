use bald_input_types::split_default_version;

#[test]
fn default_versions_split_at_the_first_double_marker() {
    for name in [b"".as_slice(), b"base", b"base@", b"base@V", b"base@older@V"] {
        assert_eq!(split_default_version(name), None);
    }
    for (name, base, version) in [
        (b"base@@V".as_slice(), b"base".as_slice(), b"V".as_slice()),
        (b"base@part@@V", b"base@part", b"V"),
        (b"base@@V@@later", b"base", b"V@@later"),
        (b"@@", b"", b""),
        (b"base@@@V", b"base", b"@V"),
    ] {
        assert_eq!(split_default_version(name), Some((base, version)));
    }
}
