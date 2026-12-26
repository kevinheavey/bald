//! Whether the paths a library search did not find are still missing.

use bald_input_file_name::absent;
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::borrow::Cow;

/// Misses of one directory from which it is listed once instead, as the
/// search that recorded them does (`bald-input-libsearch`): 200 libraries
/// sought in 800 directories leave 160,000.
const LIST_FROM: usize = 64;

/// A directory and a run of plain paths directly inside it.
type Group<'a> = (&'a str, &'a [Cow<'a, str>]);

/// Whether no path of `misses` exists, checked on the pool if there is one.
pub fn hold(par: Option<&bald_par::Par>, misses: &[Cow<'_, str>]) -> bool {
    if misses.len() < LIST_FROM {
        return misses.iter().all(|path| absent(path));
    }
    let (listed, single) = group(misses);
    match par {
        Some(par) => par.iter(&listed).all(none_listed) && par.iter(&single).all(|path| absent(path)),
        None => listed.iter().all(none_listed) && single.iter().all(|path| absent(path)),
    }
}

/// The misses worth a listing by directory, and the others.
fn group<'a>(misses: &'a [Cow<'_, str>]) -> (Vec<Group<'a>>, Vec<&'a str>) {
    // A listing cannot answer for an escaped name, dot or dot-dot.
    fn parent(path: &str) -> Option<&str> {
        let (directory, name) = path.rsplit_once('/')?;
        let plain = cfg!(unix) && !path.contains('\0') && !matches!(name, "" | "." | "..");
        (plain && !directory.is_empty()).then_some(directory)
    }

    // The writer sorts misses by path. Borrow each run instead of hashing
    // every directory twice. Renames and subdirectories can split a run;
    // a short run just gets the same direct probes as a short list.
    let mut listed = Vec::new();
    let mut single = Vec::new();
    let mut rest = misses;
    while let Some((path, tail)) = rest.split_first() {
        let Some(directory) = parent(path) else {
            single.push(path.as_ref());
            rest = tail;
            continue;
        };
        let count = 1 + tail.iter().take_while(|path| parent(path) == Some(directory)).count();
        let (run, after) = rest.split_at(count);
        if count >= LIST_FROM {
            listed.push((directory, run));
        } else {
            single.extend(run.iter().map(|path| path.as_ref()));
        }
        rest = after;
    }
    (listed, single)
}

/// Ask about a listed name too, since its entry may be a dangling symlink.
/// A missing directory settles the entire run. An incomplete listing
/// settles nothing.
fn none_listed(&(directory, paths): &Group<'_>) -> bool {
    let check = || paths.iter().all(|path| absent(path));
    let entries = match std::fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return true,
        Err(_) => return check(),
    };
    let Ok(present) = entries.map(|entry| entry.map(|entry| entry.file_name())).collect::<Result<Vec<_>, _>>() else {
        return check();
    };
    let may = maybe_present(&present);
    paths.iter().all(|path| !may(&path[directory.len() + 1..]) || absent(path))
}

/// By default a macOS volume finds `libFoo.a` when asked for `libfoo.a`.
/// Outside ASCII it folds and composes names by its own tables, so any
/// such name leaves them all to be asked for.
fn maybe_present(present: &[std::ffi::OsString]) -> impl Fn(&str) -> bool {
    let folded: Option<FxHashSet<String>> = (present.iter())
        .map(|name| name.to_str().filter(|name| name.is_ascii()).map(str::to_ascii_lowercase))
        .collect();
    move |name| {
        folded
            .as_ref()
            .is_none_or(|names| !name.is_ascii() || !names.is_empty() && names.contains(&name.to_ascii_lowercase()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_the_volume_may_fold_to_a_listed_one_is_asked_for() {
        let maybe = |present: &[&str], names: &[&'static str]| {
            let entries = present.iter().map(std::ffi::OsString::from).collect::<Vec<_>>();
            let may = maybe_present(&entries);
            names.iter().copied().filter(|name| may(name)).collect::<Vec<_>>()
        };
        assert_eq!(maybe(&["libfoo.a", "other"], &["libFoo.a", "libbar.a"]), ["libFoo.a"]);
        assert_eq!(maybe(&["libfoo.a"], &["lib\u{e9}.a", "libbar.a"]), ["lib\u{e9}.a"]);
        // The Kelvin sign folds to an ASCII `k`.
        assert_eq!(maybe(&["lib\u{212a}.a"], &["libk.a"]), ["libk.a"]);
        assert!(maybe(&[], &["libk.a"]).is_empty());
    }

    #[test]
    #[cfg(unix)]
    fn a_subdirectory_can_split_the_sorted_paths_of_its_parent() {
        let root = tempfile::tempdir().unwrap();
        let base = root.path().to_str().unwrap();
        std::fs::create_dir(root.path().join("b")).unwrap();
        let mut misses = Vec::new();
        for (prefix, count) in [("a", LIST_FROM - 1), ("b/lib", LIST_FROM), ("c", LIST_FROM + 1)] {
            misses.extend((0..count).map(|i| Cow::Owned(format!("{base}/{prefix}{i:03}"))));
        }
        let check = |paths: &[Cow<'_, str>]| {
            let expected = paths.iter().all(|path| absent(path));
            assert_eq!(hold(None, paths), expected);
            bald_test_support_par::par(|par| assert_eq!(hold(Some(par), paths), expected));
        };
        let (listed, single) = group(&misses);
        assert_eq!(single.len(), LIST_FROM - 1);
        assert_eq!(listed.iter().map(|(_, run)| run.len()).collect::<Vec<_>>(), [LIST_FROM, LIST_FROM + 1]);
        check(&misses);
        for index in [0, LIST_FROM - 2, LIST_FROM - 1, 2 * LIST_FROM - 2, 2 * LIST_FROM - 1, misses.len() - 1] {
            let path: &str = &misses[index];
            std::fs::write(path, "").unwrap();
            check(&misses);
            std::fs::remove_file(path).unwrap();
        }
        // Remapping roots can also bring unrelated runs next to each other.
        misses.reverse();
        check(&misses);
        std::fs::write(root.path().join("b/lib003"), "").unwrap();
        check(&misses);
    }

    #[test]
    #[cfg(unix)]
    fn a_library_that_appears_is_noticed_wherever_it_was_sought() {
        let root = tempfile::tempdir().unwrap();
        let at = |path: &str| format!("{}/{path}", root.path().display());
        std::fs::create_dir(at("many")).unwrap();
        std::fs::create_dir(at("few")).unwrap();
        std::fs::write(at("many/other"), "").unwrap();
        std::os::unix::fs::symlink("nowhere", at("many/lib7.a")).unwrap();
        let names = (0..200).map(|i| at(&format!("many/lib{i}.a")));
        let gone = (0..200).map(|i| at(&format!("gone/lib{i}.a")));
        let misses: Vec<Cow<'_, str>> =
            names.chain(gone).chain((0..5).map(|i| at(&format!("few/lib{i}.a")))).map(Cow::Owned).collect();
        let check = |expected: bool| {
            assert_eq!(hold(None, &misses), expected);
            bald_test_support_par::par(|par| assert_eq!(hold(Some(par), &misses), expected));
        };
        check(true);
        for path in ["many/lib150.a", "few/lib3.a", "many/nowhere"] {
            std::fs::write(at(path), "").unwrap();
            check(false);
            std::fs::remove_file(at(path)).unwrap();
            check(true);
        }
        std::fs::create_dir(at("gone")).unwrap();
        check(true);
        std::fs::create_dir(at("gone/lib9.a")).unwrap();
        check(false);
    }
}
