use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

pub mod wasm;

/// Where GNU ld for x86-64 looks for libraries after every `-L`, on Debian and Ubuntu.
pub fn x86_64_dirs() -> [&'static str; 12] {
    [
        "/usr/local/lib/x86_64-linux-gnu",
        "/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu64",
        "/usr/local/lib64",
        "/lib64",
        "/usr/lib64",
        "/usr/local/lib",
        "/lib",
        "/usr/lib",
        "/usr/x86_64-linux-gnu/lib64",
        "/usr/x86_64-linux-gnu/lib",
    ]
}

/// Look for `first`, then `second`, in each directory before the next.
fn search<D: Copy, T, N: ?Sized>(
    directories: impl IntoIterator<Item = D>,
    first: &N,
    second: Option<&N>,
    mut lookup: impl FnMut(D, &N) -> Option<T>,
) -> Option<T> {
    for dir in directories {
        if let Some(found) = lookup(dir, first) {
            return Some(found);
        }
        if let Some(second) = second
            && let Some(found) = lookup(dir, second)
        {
            return Some(found);
        }
    }
    None
}

fn find_with<D: Copy, T, N: ?Sized, B: AsRef<N>>(
    directories: impl IntoIterator<Item = D>,
    exact: Option<&N>,
    static_only: bool,
    named: impl Fn(&str) -> B,
    lookup: impl FnMut(D, &N) -> Option<T>,
) -> Option<T> {
    if let Some(exact) = exact {
        return search(directories, exact, None, lookup);
    }
    let archive = named(".a");
    if static_only {
        return search(directories, archive.as_ref(), None, lookup);
    }
    search(directories, named(".so").as_ref(), Some(archive.as_ref()), lookup)
}

/// Visit names in each directory before proceeding to the next. The caller
/// supplies the filesystem lookup so detection and linking use identical order.
pub fn find<D: Copy, T>(
    directories: impl IntoIterator<Item = D>,
    name: &str,
    static_only: bool,
    lookup: impl FnMut(D, &str) -> Option<T>,
) -> Option<T> {
    find_with(directories, name.strip_prefix(':'), static_only, |suffix| ["lib", name, suffix].concat(), lookup)
}

pub fn find_native<D: Copy, T>(
    directories: impl IntoIterator<Item = D>,
    name: &OsStr,
    static_only: bool,
    lookup: impl FnMut(D, &OsStr) -> Option<T>,
) -> Option<T> {
    #[cfg(unix)]
    let exact = {
        use std::os::unix::ffi::OsStrExt;
        name.as_bytes().strip_prefix(b":").map(OsStr::from_bytes)
    };
    #[cfg(not(unix))]
    let exact = name.to_str().and_then(|text| text.strip_prefix(':')).map(OsStr::new);
    find_with(
        directories,
        exact,
        static_only,
        |suffix| OsString::from_iter([OsStr::new("lib"), name, OsStr::new(suffix)]),
        lookup,
    )
}

/// ELF appends a rooted namespec to the search directory as a filename.
pub fn elf_candidate_path(dir: &Path, file: &OsStr) -> PathBuf {
    if file.as_encoded_bytes().starts_with(b"/") {
        let mut path = dir.as_os_str().to_owned();
        path.push("/");
        path.push(file);
        PathBuf::from(path)
    } else {
        dir.join(file)
    }
}
