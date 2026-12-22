#[cfg(unix)]
mod unix {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    #[test]
    fn native_path_bytes_and_punctuation_survive() {
        for (input, expected) in [(b"\xff/.obj".as_slice(), b"\xff/.exe".as_slice()), (b"a.b/\xfe", b"a.b/\xfe.exe")] {
            let path = bald_args_pe::coff_output_with_extension(Path::new(OsStr::from_bytes(input)), "exe");
            assert_eq!(path.as_os_str().as_bytes(), expected);
        }
    }
}

/// Unpaired surrogates, which no `str` can hold.
#[cfg(windows)]
#[test]
fn native_wide_paths_survive() {
    use std::os::windows::ffi::{OsStrExt, OsStringExt};
    let wide = |units: &[u16]| std::path::PathBuf::from(std::ffi::OsString::from_wide(units));
    for (input, expected) in [
        (&[0xD800, 0x5C, 0x2E, 0x6F][..], &[0xD800, 0x5C, 0x2E, 0x65, 0x78, 0x65][..]),
        (&[0x61, 0x2E, 0x62, 0x5C, 0xDC00], &[0x61, 0x2E, 0x62, 0x5C, 0xDC00, 0x2E, 0x65, 0x78, 0x65]),
    ] {
        assert!(
            bald_args_pe::coff_output_with_extension(&wide(input), "exe")
                .as_os_str()
                .encode_wide()
                .eq(expected.iter().copied())
        );
    }
}
