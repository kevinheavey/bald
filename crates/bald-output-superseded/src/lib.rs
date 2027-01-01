//! The caches of binaries cargo no longer builds.
//!
//! cargo names a binary `<name>-<hash>`, and the hash follows the crate's
//! dependencies and features: a change to either and the next build links
//! `<name>-<other hash>`, with a cold cache, and never touches the old
//! binary again. An `--incremental` link keeps beside each a cache and a
//! copy of the output, as large as the binary together or larger; a day's
//! work on a large program left tens of gigabytes of them.
//!
//! Newer cargos keep the hash in the directory instead
//! (`build/<package>/<hash>/out/<name>`), each with its cache in
//! `<hash>/.<name>.bald-cache.d`: the other hashes are then its siblings.
//!
//! After a link of such a binary, the caches of the same name with other
//! hashes go, but for the few used last (a test binary and a benchmark of
//! the crate are built in turn with it) and any used within the hour. The
//! old binaries are cargo's, and stay.
use bald_failure::Failure;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// The other hashes' caches kept whatever their age.
const KEPT: usize = 3;
/// A cache used this recently is kept too.
const RECENT: Duration = Duration::from_secs(60 * 60);

/// Whether `hash` is one as cargo writes them.
fn is_hash(hash: &str) -> bool {
    hash.len() == 16 && hash.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// What ends the names of a Windows target's binaries, after the hash.
fn extension(name: &str) -> &'static str {
    [".exe", ".dll"].into_iter().find(|extension| name.ends_with(extension)).unwrap_or("")
}

/// `<name>` and `<hash>` of a file name cargo gave a binary, less its
/// [`extension`].
fn parts(name: &str) -> Option<(&str, &str)> {
    name.rsplit_once('-').filter(|(stem, hash)| !stem.is_empty() && is_hash(hash))
}

/// Remove what the links of `output`'s other hashes kept beside them, if
/// `cache` is beside `output` under its name. Best effort.
pub fn sweep(output: &Path, cache: &Path) {
    let _ = sweep_at(output, cache, SystemTime::now());
}

fn sweep_at(output: &Path, cache: &Path, now: SystemTime) -> Result<(), Failure> {
    let name = output.file_name().ok_or(Failure::Unproven)?.to_str().ok_or(Failure::Unproven)?;
    let default = bald_default_cache::default_cache_path(output).as_deref() == Some(cache);
    // The default cache is above `out/` only in a unit's directory.
    if default && cache.ancestors().nth(2) != output.parent() {
        return sweep_units(name, cache.ancestors().nth(2).ok_or(Failure::Unproven)?, now);
    }
    let extension = extension(name);
    let (stem, hash) = parts(name.strip_suffix(extension).ok_or(Failure::Unproven)?).ok_or(Failure::Unproven)?;
    if default {
        return sweep_directories(cache.parent().ok_or(Failure::Unproven)?, (stem, hash, extension), now);
    }
    let directory = output.parent().filter(|_| cache.parent() == output.parent()).ok_or(Failure::Unproven)?;
    let directory = if directory.as_os_str().is_empty() { Path::new(".") } else { directory };
    // What the cache's name adds to the output's: its side files add more.
    let suffix = cache
        .file_name()
        .ok_or(Failure::Unproven)?
        .to_str()
        .ok_or(Failure::Unproven)?
        .strip_prefix(name)
        .filter(|suffix| !suffix.is_empty())
        .ok_or(Failure::Unproven)?;
    let suffix = &format!("{extension}{suffix}");
    let prefix = format!("{stem}-");
    let names: Vec<String> = (std::fs::read_dir(directory).map_err(|_| Failure::Io)?)
        .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
        .filter(|entry| entry.starts_with(&prefix))
        .collect();
    // Each other hash's cache, with when a link last wrote it.
    let other = |entry: &String| {
        let other = entry.strip_prefix(&prefix)?.strip_suffix(suffix)?;
        (parts(entry.strip_suffix(suffix)?)? == (stem, other) && other != hash).then_some(())?;
        let written = std::fs::symlink_metadata(directory.join(entry)).ok().filter(|m| m.is_file())?.modified().ok()?;
        Some((written, format!("{prefix}{other}{suffix}")))
    };
    let mut caches: Vec<(SystemTime, String)> = names.iter().filter_map(other).collect();
    caches.sort_unstable_by(|a, b| b.cmp(a));
    for (written, cache) in caches.into_iter().skip(KEPT) {
        if now.duration_since(written).is_ok_and(|age| age > RECENT) {
            for entry in names.iter().filter(|entry| entry.starts_with(&cache)) {
                let _ = std::fs::remove_file(directory.join(entry));
            }
        }
    }
    Ok(())
}

/// [`sweep_at`] for the default caches: each in a directory of its own
/// beside its binary (`.<name>-<hash>.bald-cache.d`), last written when its
/// cache file was.
fn sweep_directories(
    cache_directory: &Path,
    (stem, hash, extension): (&str, &str, &str),
    now: SystemTime,
) -> Result<(), Failure> {
    let directory = cache_directory.parent().filter(|parent| !parent.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let prefix = format!(".{stem}-");
    let other = |entry: std::fs::DirEntry| {
        let entry = entry.file_name().into_string().ok()?;
        let binary = bald_default_cache::cache_directory_output(&entry)?;
        let (other_stem, other) = parts(binary.strip_suffix(extension)?)?;
        (other_stem == stem && other != hash).then_some(())?;
        let cache = directory.join(&entry).join(format!("{binary}.bald-cache"));
        let written = std::fs::symlink_metadata(cache).ok().filter(|m| m.is_file())?.modified().ok()?;
        Some((written, entry))
    };
    let caches = (std::fs::read_dir(directory).map_err(|_| Failure::Io)?)
        .filter_map(Result::ok)
        .filter(|entry| entry.file_name().to_str().is_some_and(|name| name.starts_with(&prefix)))
        .filter_map(other)
        .map(|(written, entry)| (written, directory.join(entry)))
        .collect();
    remove_unused(caches, now);
    Ok(())
}

/// [`sweep_at`] for `name` in `unit`, `build/<package>/<hash>`: the caches
/// of the same binary in the package's other units.
fn sweep_units(name: &str, unit: &Path, now: SystemTime) -> Result<(), Failure> {
    let hash =
        unit.file_name().ok_or(Failure::Unproven)?.to_str().filter(|hash| is_hash(hash)).ok_or(Failure::Unproven)?;
    let other = |entry: std::fs::DirEntry| {
        let other = entry.file_name().into_string().ok().filter(|other| is_hash(other) && other != hash)?;
        // (A name may carry its unit's hash too.)
        let binary = name.replace(hash, &other);
        let directory = entry.path().join(bald_default_cache::cache_directory_name(binary.as_ref()));
        let cache = std::fs::symlink_metadata(directory.join(format!("{binary}.bald-cache"))).ok()?;
        Some((cache.is_file().then_some(cache)?.modified().ok()?, directory))
    };
    remove_unused(
        std::fs::read_dir(unit.parent().ok_or(Failure::Unproven)?)
            .map_err(|_| Failure::Io)?
            .filter_map(|entry| other(entry.ok()?))
            .collect(),
        now,
    );
    Ok(())
}

/// Remove the cache directories, each with when its cache was last written,
/// but for the [`KEPT`] last used and the [`RECENT`].
fn remove_unused(mut caches: Vec<(SystemTime, PathBuf)>, now: SystemTime) {
    caches.sort_unstable_by(|a, b| b.cmp(a));
    for (written, directory) in caches.into_iter().skip(KEPT) {
        if now.duration_since(written).is_ok_and(|age| age > RECENT) {
            let _ = std::fs::remove_dir_all(directory);
        }
    }
}

#[test]
fn default_caches_of_other_hashes_go_but_the_last_used_and_the_recent() {
    for extension in ["", ".exe", ".dll"] {
        default_caches_go(extension);
    }
}

#[cfg(test)]
fn default_caches_go(extension: &str) {
    let directory = tempfile::tempdir().unwrap();
    // Cargo's target/ is a cache directory: the caches are beside the binaries.
    std::fs::write(directory.path().join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    let at = |name: &str| directory.path().join(name);
    let now = SystemTime::now();
    let hash = |n: u32| format!("{n:016x}");
    for n in 1..=6 {
        let binary = format!("tool-{}{extension}", hash(n));
        std::fs::write(at(&binary), b"x").unwrap();
        std::fs::create_dir(at(&format!(".{binary}.bald-cache.d"))).unwrap();
        for side in ["", ".output"] {
            let file = std::fs::File::create(at(&format!(".{binary}.bald-cache.d/{binary}.bald-cache{side}"))).unwrap();
            file.set_modified(now - Duration::from_secs(3600 * u64::from(10 - n))).unwrap();
        }
    }
    let output = at(&format!("tool-{}{extension}", hash(9)));
    let cache = bald_default_cache::default_cache_path(&output).unwrap();
    // Another kind of binary with a hash of its own is not this one.
    let other = at(&format!(".tool-{}.so.bald-cache.d", hash(1)));
    std::fs::create_dir(&other).unwrap();
    sweep_at(&output, &cache, now).unwrap();
    assert!(other.exists());
    for n in 1..=6 {
        assert!(at(&format!("tool-{}{extension}", hash(n))).exists());
        assert_eq!(at(&format!(".tool-{}{extension}.bald-cache.d", hash(n))).exists(), n > 3, "{n}{extension}");
    }
}

#[test]
fn caches_in_other_cargo_units_go_but_the_last_used_and_the_recent() {
    let target = tempfile::tempdir().unwrap();
    std::fs::write(target.path().join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55\n").unwrap();
    let now = SystemTime::now();
    // A unit's binary with a cache last written `minutes` ago.
    let link = |package: &str, unit: &str, name: &str, minutes: u64| {
        let output = target.path().join("debug/build").join(package).join(unit).join("out").join(name);
        std::fs::create_dir_all(output.parent().unwrap()).unwrap();
        std::fs::write(&output, b"x").unwrap();
        let cache = bald_default_cache::default_cache_path(&output).unwrap();
        assert_eq!(cache.ancestors().nth(2) == output.ancestors().nth(2), is_hash(unit), "in the unit");
        std::fs::create_dir_all(cache.parent().unwrap()).unwrap();
        std::fs::write(cache.with_extension("bald-cache.output"), b"x").unwrap();
        let file = std::fs::File::create(&cache).unwrap();
        file.set_modified(now - Duration::from_secs(60 * minutes)).unwrap();
        (output, cache)
    };
    let hash = |n: u64| format!("{n:016x}");
    for name in [|_: &str| "tool".to_owned(), |hash: &str| format!("tests-{hash}"), |_: &str| "tool.exe".to_owned()] {
        let links: Vec<_> = (1..=6).map(|n| link("tool", &hash(n), &name(&hash(n)), 60 * (10 - n))).collect();
        let kept = [
            link("tool", &hash(1), "helper", 6000),
            link("other", &hash(1), &name(&hash(1)), 6000),
            link("tool", "not-a-unit", &name(&hash(1)), 6000),
        ];
        let (output, cache) = link("tool", &hash(9), &name(&hash(9)), 0);
        sweep_at(&output, &cache, now).unwrap();
        for (n, (output, cache)) in (1..).zip(&links) {
            assert!(output.exists(), "the binaries are cargo's");
            assert_eq!(cache.parent().unwrap().exists(), n > 3, "{n}");
        }
        assert!(cache.exists() && kept.iter().all(|(_, cache)| cache.exists()));
        // Four more used within the hour all stay, and the older ones go.
        let recent: Vec<_> = (11..=14).map(|n| link("tool", &hash(n), &name(&hash(n)), 30)).collect();
        sweep_at(&output, &cache, now).unwrap();
        assert!(recent.iter().all(|(_, cache)| cache.exists()));
        assert!(links.iter().all(|(_, cache)| !cache.exists()));
        for (_, cache) in &recent {
            std::fs::remove_dir_all(cache.parent().unwrap()).unwrap();
        }
    }
}

#[test]
fn caches_of_other_hashes_go_but_the_last_used_and_the_recent() {
    let directory = tempfile::tempdir().unwrap();
    let at = |name: &str| directory.path().join(name);
    let now = SystemTime::now();
    let hash = |n: u32| format!("{n:016x}");
    // Six other hashes, the first used longest ago, and one of another name.
    for n in 1..=6 {
        for side in ["", ".bald-cache", ".bald-cache.output", ".bald-cache.output.stamp"] {
            let file = std::fs::File::create(at(&format!("tool-{}{side}", hash(n)))).unwrap();
            file.set_modified(now - Duration::from_secs(3600 * u64::from(10 - n))).unwrap();
        }
    }
    for name in [format!("other-{}.bald-cache", hash(1)), format!("tool-{}", hash(9)), "tool-short.bald-cache".into()] {
        let file = std::fs::File::create(at(&name)).unwrap();
        file.set_modified(now - Duration::from_secs(3600 * 100)).unwrap();
    }
    let output = at(&format!("tool-{}", hash(9)));
    // A cache elsewhere says nothing of what is beside the output.
    assert!(sweep_at(&output, Path::new("/elsewhere/cache"), now).is_err());
    assert!(at(&format!("tool-{}.bald-cache", hash(1))).exists());
    sweep_at(&output, &at(&format!("tool-{}.bald-cache", hash(9))), now).unwrap();
    for n in 1..=6 {
        // The binaries stay; the three used last keep their caches.
        assert!(at(&format!("tool-{}", hash(n))).exists());
        for side in [".bald-cache", ".bald-cache.output", ".bald-cache.output.stamp"] {
            assert_eq!(at(&format!("tool-{}{side}", hash(n))).exists(), n > 3, "{n}{side}");
        }
    }
    assert!(at(&format!("other-{}.bald-cache", hash(1))).exists());
    assert!(at("tool-short.bald-cache").exists());
    // Used within the hour, a fourth stays.
    let file = std::fs::File::options().write(true).open(at(&format!("tool-{}.bald-cache", hash(4)))).unwrap();
    file.set_modified(now - Duration::from_secs(3600 * 20)).unwrap();
    let recent = std::fs::File::create(at(&format!("tool-{}.bald-cache", hash(7)))).unwrap();
    recent.set_modified(now - Duration::from_secs(60)).unwrap();
    for n in [5, 6] {
        let file = std::fs::File::options().write(true).open(at(&format!("tool-{}.bald-cache", hash(n)))).unwrap();
        file.set_modified(now - Duration::from_secs(30)).unwrap();
    }
    let older = std::fs::File::create(at(&format!("tool-{}.bald-cache", hash(8)))).unwrap();
    older.set_modified(now - Duration::from_secs(90)).unwrap();
    sweep_at(&output, &at(&format!("tool-{}.bald-cache", hash(9))), now).unwrap();
    assert!(at(&format!("tool-{}.bald-cache", hash(8))).exists());
    assert!(!at(&format!("tool-{}.bald-cache", hash(4))).exists());
}

#[test]
fn caches_beside_windows_binaries_of_other_hashes_go() {
    let directory = tempfile::tempdir().unwrap();
    let now = SystemTime::now();
    let at = |n: u32, side: &str| directory.path().join(format!("tool-{n:016x}.exe{side}"));
    for n in 1..=6 {
        for side in ["", ".bald-cache", ".bald-cache.pe-incr"] {
            let file = std::fs::File::create(at(n, side)).unwrap();
            file.set_modified(now - Duration::from_secs(3600 * u64::from(10 - n))).unwrap();
        }
    }
    sweep_at(&at(9, ""), &at(9, ".bald-cache"), now).unwrap();
    for n in 1..=6 {
        assert!(at(n, "").exists());
        assert_eq!(at(n, ".bald-cache").exists(), n > 3, "{n}");
        assert_eq!(at(n, ".bald-cache.pe-incr").exists(), n > 3, "{n}");
    }
}
