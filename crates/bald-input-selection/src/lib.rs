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

/// How many bytes in front of a path stand for the sysroot: one for `=`, eight for `$SYSROOT`, and none otherwise.
pub fn sysroot_marker(path: &[u8]) -> usize {
    if path.is_empty() {
        return 0;
    }
    if path[0] == b'=' {
        return 1;
    }
    if path.len() >= 8
        && path[0] == b'$'
        && path[1] == b'S'
        && path[2] == b'Y'
        && path[3] == b'S'
        && path[4] == b'R'
        && path[5] == b'O'
        && path[6] == b'O'
        && path[7] == b'T'
    {
        return 8;
    }
    0
}

/// A directory of a search, by its place in the list that it is from.
pub enum Directory {
    /// From the command or a script.
    Given(usize),
    /// One that the linker always searches.
    Usual(usize),
}

/// The directory that GNU ld searches as number `index`. The first `first` of
/// the `listed` ones are from the command. The usual ones come after them, and
/// those of scripts last. `usual` tells how many there are, if the search gets
/// that far.
#[inline]
pub fn directory(index: usize, first: usize, listed: usize, usual: impl FnOnce() -> usize) -> Option<Directory> {
    if index < first {
        return Some(Directory::Given(index));
    }
    let usual = usual();
    if index - first < usual {
        return Some(Directory::Usual(index - first));
    }
    if index - usual < listed {
        return Some(Directory::Given(index - usual));
    }
    None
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

/// Where a relative name in a library script can lie.
pub enum ScriptPlace<N, H, D> {
    /// Next to the script.
    Near(N),
    /// The name as it is.
    Here(H),
    /// Below a directory of the search path.
    Below(D),
}

/// Look next to the script, then for the name as it is, then in each directory.
pub fn find_script_input<N, H, D, T>(
    near: N,
    here: H,
    directories: impl IntoIterator<Item = D>,
    mut lookup: impl FnMut(ScriptPlace<N, H, D>) -> Option<T>,
) -> Option<T> {
    if let Some(found) = lookup(ScriptPlace::Near(near)) {
        return Some(found);
    }
    find_from_here(here, directories, lookup)
}

/// Look for the name as it is, then in each directory. This finds the file of an INCLUDE.
pub fn find_from_here<N, H, D, T>(
    here: H,
    directories: impl IntoIterator<Item = D>,
    mut lookup: impl FnMut(ScriptPlace<N, H, D>) -> Option<T>,
) -> Option<T> {
    if let Some(found) = lookup(ScriptPlace::Here(here)) {
        return Some(found);
    }
    for dir in directories {
        if let Some(found) = lookup(ScriptPlace::Below(dir)) {
            return Some(found);
        }
    }
    None
}

/// How many bytes of a script's path name the directory in which GNU ld looks
/// for the script's files: all before the slashes in front of the last name.
/// None of them stand for the working directory, also for a script in `/`.
pub fn script_directory(script: &[u8]) -> usize {
    let mut end = script.len();
    while end > 0 && script[end - 1] != b'/' {
        end -= 1;
    }
    while end > 0 && script[end - 1] == b'/' {
        end -= 1;
    }
    end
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
