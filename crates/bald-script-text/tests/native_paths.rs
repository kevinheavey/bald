#[cfg(unix)]
use std::ffi::OsStr;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[test]
fn script_parents_keep_only_a_root_separator() {
    let cases = [("a.ld", ""), ("/a.ld", "/"), ("dir/a.ld", "dir"), ("dir//a.ld", "dir/"), ("/dir/a.ld", "/dir")];
    #[cfg(windows)]
    let windows = [(r"C:\a.ld", r"C:\"), (r"C:\dir\a.ld", r"C:\dir"), (r"dir\sub/a.ld", r"dir\sub")];
    #[cfg(not(windows))]
    let windows = [(r"C:\a.ld", "")];
    for (script, parent) in cases.into_iter().chain(windows) {
        // Compare the spelling, not the components.
        assert_eq!(bald_script_text::script_parent(Path::new(script)).as_os_str(), parent, "{script}");
    }
}

#[test]
#[cfg(unix)]
fn gnu_script_parents_have_no_separator_at_the_end() {
    // GNU ld 2.44 opens these directories, also `.` for a script in the root.
    let cases = [("a.ld", "."), ("/a.ld", "."), ("//a.ld", "."), ("dir/a.ld", "dir"), ("dir///a.ld", "dir")];
    for (script, parent) in cases.into_iter().chain([("./a.ld", "."), ("/d//e/.//a.ld", "/d//e/.")]) {
        assert_eq!(bald_script_text::gnu_script_parent(Path::new(script)).as_os_str(), parent, "{script}");
    }
}

#[test]
#[cfg(windows)]
fn unpaired_surrogates_survive() {
    use std::os::windows::ffi::{OsStrExt, OsStringExt};
    let units = |text: &str| text.encode_utf16().collect::<Vec<u16>>();
    let path = |prefix: &str, rest: &[u16]| std::ffi::OsString::from_wide(&[&units(prefix), rest].concat());
    let name = [&[0xD800, 0x00E9], units(r"\f").as_slice()].concat();
    let script = path("", &name);
    let parent = bald_script_text::script_parent(Path::new(&script));
    assert_eq!(parent.as_os_str().encode_wide().collect::<Vec<_>>(), name[..2]);
    for prefix in ["=", "$SYSROOT", "${SYSROOT}"] {
        let input = path(prefix, &name);
        let rest = bald_script_text::sysroot_rest(Path::new(&input)).unwrap();
        assert_eq!(rest.as_os_str().encode_wide().collect::<Vec<_>>(), name);
    }
}

#[test]
#[cfg(unix)]
fn native_path_bytes_and_punctuation_survive() {
    let script = Path::new(OsStr::from_bytes(b"/\xff/./dir/file.ld"));
    assert_eq!(bald_script_text::script_parent(script).as_os_str().as_bytes(), b"/\xff/./dir");
    for prefix in ["=", "$SYSROOT", "${SYSROOT}"] {
        let bytes = [prefix.as_bytes(), b"//\xfe/file"].concat();
        let tail = bald_script_text::sysroot_rest(Path::new(OsStr::from_bytes(&bytes))).unwrap();
        assert_eq!(tail.as_os_str().as_bytes(), b"//\xfe/file");
    }
}
