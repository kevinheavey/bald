#[cfg(unix)]
mod unix {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    #[test]
    fn native_path_bytes_and_punctuation_survive() {
        let output = Path::new(OsStr::from_bytes(b"out\xfe"));
        for (input, expected) in
            [(b"\xff%/%".as_slice(), b"\xffout\xfe/%".as_slice()), (b"\xff%", b"\xffout\xfe.map"), (b"x\xff", b"x\xff")]
        {
            let path = bald_args_gnu_defaults::map_path(Path::new(OsStr::from_bytes(input)), output);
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
        (&[0xD800, 0x25, 0x2F, 0x25][..], &[0xD800, 0x6F, 0xD801, 0x2F, 0x25][..]),
        (&[0xD800, 0x25], &[0xD800, 0x6F, 0xD801, 0x2E, 0x6D, 0x61, 0x70]),
        (&[0x78, 0xDC00], &[0x78, 0xDC00]),
    ] {
        assert!(
            bald_args_gnu_defaults::map_path(&wide(input), &wide(&[0x6F, 0xD801]))
                .as_os_str()
                .encode_wide()
                .eq(expected.iter().copied())
        );
    }
}
