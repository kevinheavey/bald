use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

pub mod wasm;

enum Candidates<'a, N: ?Sized> {
    One(&'a N),
    SharedThenArchive { shared: &'a N, archive: &'a N },
}

impl<N: ?Sized> Candidates<'_, N> {
    fn find<D: Copy, T>(
        self,
        directories: impl IntoIterator<Item = D>,
        mut lookup: impl FnMut(D, &N) -> Option<T>,
    ) -> Option<T> {
        let mut dirs = directories.into_iter();
        match self {
            Self::One(file) => dirs.find_map(|dir| lookup(dir, file)),
            Self::SharedThenArchive { shared, archive } => {
                dirs.find_map(|dir| lookup(dir, shared).or_else(|| lookup(dir, archive)))
            }
        }
    }
}

fn find_with<D: Copy, T, N: ?Sized, B: AsRef<N>>(
    directories: impl IntoIterator<Item = D>,
    exact: Option<&N>,
    static_only: bool,
    named: impl Fn(&str) -> B,
    lookup: impl FnMut(D, &N) -> Option<T>,
) -> Option<T> {
    if let Some(exact) = exact {
        return Candidates::One(exact).find(directories, lookup);
    }
    let archive = named(".a");
    let shared;
    let candidates = if static_only {
        Candidates::One(archive.as_ref())
    } else {
        shared = named(".so");
        Candidates::SharedThenArchive { shared: shared.as_ref(), archive: archive.as_ref() }
    };
    candidates.find(directories, lookup)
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
