use bald_c2_inputs::Inputs;

#[test]
fn full_debug_needs_owners_without_requesting_an_ipdb() {
    let full = Inputs::parse(b"BC26\x64\x86\x00\x41!").unwrap();
    assert!(full.debug && full.gc && !full.incremental && !full.omit_types);
    let preserved = Inputs::parse(b"BC26\x64\x86\0\0!").unwrap();
    assert!(!preserved.debug && !preserved.incremental && !preserved.omit_types);
    for version in *b"56" {
        let mut bytes = *b"BC25\x64\x86\x00\x02!";
        bytes[3] = version;
        let incremental = Inputs::parse(&bytes).unwrap();
        assert!(incremental.debug && incremental.incremental);
    }
    let release = Inputs::parse(b"BC26\x64\x86\x00\x22!").unwrap();
    assert!(!release.debug && release.incremental && release.omit_types);
    for bytes in [b"BC25\x64\x86\x00\x40!", b"BC26\x64\x86\x00\x60!", b"BC26\x64\x86\x00\x42!"] {
        assert!(Inputs::parse(bytes).is_err());
    }
}
