//! Whether the paths a library search did not find are still missing.

use bald_input_file_name::absent;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;

/// Misses of one directory from which it is listed once instead, as the
/// search that recorded them does (`bald-input-libsearch`): 200 libraries
/// sought in 800 directories leave 160,000.
const LIST_FROM: usize = 64;

/// The misses of one directory, by name: all plain ones.
type Group<'a> = (&'a str, Vec<&'a str>);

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
    // An escaped name is not the one a listing has.
    let split = |path: &'a str| {
        let plain = |name| cfg!(unix) && !path.contains('\0') && !matches!(name, "" | "." | "..");
        path.rsplit_once('/').filter(|&(directory, name)| !directory.is_empty() && plain(name))
    };
    let mut listed: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for (directory, name) in misses.iter().filter_map(|path| split(path)) {
        listed.entry(directory).or_default().push(name);
    }
    listed.retain(|_, names| names.len() >= LIST_FROM);
    let single = misses.iter().map(|path| &**path);
    let single = single.filter(|path| split(path).is_none_or(|(directory, _)| !listed.contains_key(directory)));
    let single = single.collect();
    (listed.into_iter().collect(), single)
}

/// Whether the directory has none of `names`. A name it may list is asked
/// for itself, as a dangling link is listed; so are all if it has no listing.
fn none_listed((directory, names): &Group<'_>) -> bool {
    let missing = |name: &str| absent(&format!("{directory}/{name}"));
    let entries = match std::fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return true,
        Err(_) => return names.iter().all(|name| missing(name)),
    };
    let Ok(present) = entries.map(|entry| entry.map(|entry| entry.file_name())).collect::<Result<Vec<_>, _>>() else {
        return names.iter().all(|name| missing(name));
    };
    maybe_present(&present, names).into_iter().all(missing)
}

/// Those of `names` a directory listing `present` may have. By default a
/// macOS volume finds `libFoo.a` when asked for `libfoo.a`: ASCII case is
/// ignored. Outside ASCII it folds and composes names by its own tables, so
/// any such name leaves them all to be asked for.
fn maybe_present<'a>(present: &[std::ffi::OsString], names: &[&'a str]) -> Vec<&'a str> {
    let folded: Option<FxHashSet<String>> = (present.iter())
        .map(|name| name.to_str().filter(|name| name.is_ascii()).map(str::to_ascii_lowercase))
        .collect();
    let may = |name: &str| {
        folded.as_ref().is_none_or(|folded| !name.is_ascii() || folded.contains(&name.to_ascii_lowercase()))
    };
    names.iter().copied().filter(|name| may(name)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_the_volume_may_fold_to_a_listed_one_is_asked_for() {
        let maybe = |present: &[&str], names: &[&'static str]| {
            maybe_present(&present.iter().map(std::ffi::OsString::from).collect::<Vec<_>>(), names)
        };
        assert_eq!(maybe(&["libfoo.a", "other"], &["libFoo.a", "libbar.a"]), ["libFoo.a"]);
        assert_eq!(maybe(&["libfoo.a"], &["lib\u{e9}.a", "libbar.a"]), ["lib\u{e9}.a"]);
        // The Kelvin sign folds to an ASCII `k`.
        assert_eq!(maybe(&["lib\u{212a}.a"], &["libk.a"]), ["libk.a"]);
        assert!(maybe(&[], &["libk.a"]).is_empty());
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
