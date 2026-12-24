use bald_elf_types::Arch;
use bald_input_cache_state::CacheHandles;
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use std::cell::OnceCell;
use std::path::{Path, PathBuf};

#[test]
fn inferred_defaults_respect_explicit_target_and_empty_sysroot() {
    let storage = LinkStorage::new();
    let cache = CacheHandles::new(None);
    let context = InputContext::new(&storage, cache.recorder(), false, false, None)
        .with_default_library_dirs(true, None)
        .with_sysroot(Some(Path::new("")));
    let dirs = context.default_library_dirs(Some(Arch::Aarch64));
    assert!(dirs.contains(&PathBuf::from("/usr/lib/aarch64-linux-gnu")));
    assert!(!dirs.contains(&PathBuf::from("/usr/lib/x86_64-linux-gnu")));
    assert_eq!(
        context.script_input_path(Path::new("input.ld"), Path::new("=/usr/lib/libfoo.so"), &OnceCell::new()),
        Path::new("/usr/lib/libfoo.so")
    );
    let context = context.with_default_library_dirs(true, Some(Arch::X86));
    assert!(context.default_library_dirs(Some(Arch::Aarch64)).contains(&PathBuf::from("/usr/lib/i386-linux-gnu")));
    assert!(context.with_default_library_dirs(false, None).default_library_dirs(Some(Arch::X86)).is_empty());
}

#[cfg(unix)]
#[test]
fn sysroot_directory_bytes_remain_native() {
    use std::os::unix::ffi::OsStrExt as _;
    let storage = LinkStorage::new();
    let cache = CacheHandles::new(None);
    let root = Path::new(std::ffi::OsStr::from_bytes(b"/sdk\xff"));
    let context = InputContext::new(&storage, cache.recorder(), false, false, None)
        .with_default_library_dirs(true, Some(Arch::Aarch64))
        .with_sysroot(Some(root));
    assert!(
        context
            .default_library_dirs(None)
            .iter()
            .any(|dir| dir.as_os_str().as_bytes() == b"/sdk\xff/usr/lib/aarch64-linux-gnu")
    );
}

#[test]
fn script_sysroot_markers_follow_personality() {
    let storage = LinkStorage::new();
    let cache = CacheHandles::new(None);
    for lld in [false, true] {
        let context = InputContext::new(&storage, cache.recorder(), false, false, None)
            .with_lld(lld)
            .with_sysroot(Some(Path::new("/sdk")));
        // Neither linker knows a marker with braces.
        for marker in ["$SYSROOT/lib", "${SYSROOT}/lib", "=/lib"] {
            let expected = if marker.starts_with(if lld { "$" } else { "${" }) {
                Path::new(marker)
            } else {
                Path::new("/sdk/lib")
            };
            assert_eq!(context.expand_search_dir(Path::new(marker)), expected);
            assert_eq!(context.script_input_path(Path::new("a.ld"), Path::new(marker), &OnceCell::new()), expected);
        }
        // SEARCH_DIR("=lib"): lld appends a path component, GNU ld the bytes.
        let expected = if lld { Path::new("/sdk/lib") } else { Path::new("/sdklib") };
        assert_eq!(context.expand_search_dir(Path::new("=lib")), expected);
    }
}

/// The reference linkers put the bytes together, which `-t` and the patterns of a script see.
#[cfg(unix)]
#[test]
fn sysroot_keeps_its_spelling() {
    let storage = LinkStorage::new();
    let cache = CacheHandles::new(None);
    for (root, absolute, relative, first) in [
        ("/sdk/", "/sdk//a.o", "/sdk/a.o", "/sdk//usr/local/lib/x86_64-linux-gnu"),
        ("sdk", "sdk/a.o", "sdka.o", "sdk/usr/local/lib/x86_64-linux-gnu"),
        ("/", "/a.o", "a.o", "/usr/local/lib/x86_64-linux-gnu"),
        ("//", "///a.o", "//a.o", "///usr/local/lib/x86_64-linux-gnu"),
    ] {
        let context = InputContext::new(&storage, cache.recorder(), false, false, None)
            .with_default_library_dirs(true, Some(Arch::X86_64))
            .with_sysroot(Some(Path::new(root)));
        let inside = OnceCell::from(true);
        let input =
            |name: &str| context.script_input_path(Path::new("a.ld"), Path::new(name), &inside).into_os_string();
        assert_eq!((input("/a.o"), input("=/a.o")), (absolute.into(), absolute.into()), "{root}");
        assert_eq!((input("=a.o"), input("$SYSROOTa.o")), (relative.into(), relative.into()), "{root}");
        assert!(context.default_library_dirs(None).iter().any(|dir| dir.as_os_str() == first), "{root}");
    }
}

#[cfg(unix)]
#[test]
fn lld_script_input_keeps_native_bytes_and_both_separators() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    let storage = LinkStorage::new();
    let cache = CacheHandles::new(None);
    let context = InputContext::new(&storage, cache.recorder(), false, false, None).with_lld(true);
    let script = Path::new("a.ld");
    let input = Path::new(OsStr::from_bytes(b"=/lib/\xff.so"));
    let plain = context.script_input_path(script, input, &OnceCell::new());
    assert_eq!(plain.as_os_str().as_bytes(), b"/lib/\xff.so");
    let context = context.with_sysroot(Some(Path::new("/sdk")));
    let rooted = context.script_input_path(script, input, &OnceCell::new());
    assert_eq!(rooted.as_os_str().as_bytes(), b"/sdk//lib/\xff.so");
}
