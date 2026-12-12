use bald_script_name::Name;

#[test]
fn text_and_raw_preserve_identity() {
    for bytes in [b"ordinary".as_slice(), b"raw_\xff", b"raw_\xc3", "raw_�".as_bytes()] {
        let name: Name = bytes.into();
        assert_eq!(name.as_bytes(), bytes);
        if let Ok(text) = std::str::from_utf8(bytes) {
            assert_eq!(format!("{name:?}"), format!("{text:?}"));
        }
    }
}
