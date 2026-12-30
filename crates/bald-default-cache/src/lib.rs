//! Where a link keeps its relink cache when nothing names one: in the
//! user's cache directory, or beside an output that is itself in a cache
//! directory (Cargo's `target/`).

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime};

/// Whether a relink cache may live at `path`. A device or FIFO
/// (`BALD_CACHE=/dev/null`, `mkfifo out.bald-cache`) holds none: reading a
/// FIFO waits for a writer that never comes, and the rename that stores a
/// cache would replace the node itself.
pub fn holds_cache(path: &Path) -> bool {
    std::fs::metadata(path).ok().is_none_or(|metadata| metadata.is_file() || metadata.is_dir())
}

/// The user's cache directory: `$XDG_CACHE_HOME` (else `~/.cache`), or
/// `%LOCALAPPDATA%` on Windows. Bald keeps its own under `bald/` there.
pub fn user_cache_root() -> Option<PathBuf> {
    use bald_env::{Var, get};
    if let Some(root) = bald_env::internal_user_cache() {
        return Some(root).filter(|root| root.is_absolute());
    }
    #[cfg(windows)]
    let root = get(Var::LocalAppData).filter(|root| !root.is_empty()).map(PathBuf::from);
    #[cfg(not(windows))]
    let root = get(Var::XdgCacheHome)
        .filter(|root| !root.is_empty())
        .map(PathBuf::from)
        .or_else(|| get(Var::Home).and_then(|home| home_cache(Path::new(&home))));
    root.filter(|root| root.is_absolute())
}

/// `home`'s `.cache`. A home that does not exist has none: package builds
/// name one so (`/nonexistent`, `/homeless-shelter`) that nothing may make.
pub fn home_cache(home: &Path) -> Option<PathBuf> {
    home.is_dir().then(|| home.join(".cache"))
}

/// What the directory of an output's default relink cache adds to the
/// output's name, after a leading dot (`cache_directory_name`).
pub const CACHE_DIRECTORY_SUFFIX: &str = ".bald-cache.d";

/// The directory of output `name`'s default relink cache:
/// `.<name>.bald-cache.d`. The leading dot keeps it out of a build's
/// `<name>.*` (Chromium's reorder-imports.py copies every `chrome.exe.*`
/// beside it, and cannot copy a directory) and of `*`, as a dot-file.
pub fn cache_directory_name(name: &OsStr) -> std::ffi::OsString {
    let mut directory = std::ffi::OsString::from(".");
    directory.push(name);
    directory.push(CACHE_DIRECTORY_SUFFIX);
    directory
}

/// The output whose default relink cache directory `directory` is named.
pub fn cache_directory_output(directory: &str) -> Option<&str> {
    directory.strip_prefix('.')?.strip_suffix(CACHE_DIRECTORY_SUFFIX).filter(|name| !name.is_empty())
}

/// Cargo's layout is `build/<package>/<16-hex-unit>/out/<artifact>`.
/// Recent Cargo versions remove the entire out directory on every build.
fn cargo_unit(path: &Path) -> bool {
    path.file_name().is_some_and(|name| {
        let bytes = name.as_encoded_bytes();
        bytes.len() == 16 && bytes.iter().all(u8::is_ascii_hexdigit)
    }) && path.parent().and_then(Path::parent).and_then(Path::file_name) == Some(OsStr::new("build"))
}

/// Where cargo uplifts an output rustc links, which cargo hard-links to the
/// output after each build: from its `deps` directory, the same name one
/// directory up (`target/debug/deps/app.wasm` to `target/debug/app.wasm`);
/// from a newer cargo's build directory, `target/debug/build/<package>/
/// <hash>/out/my_app.wasm`, the profile directory under the binary's name,
/// which may have a hyphen where the file has an underscore (`my-app.exe`, its
/// PDB `my_app.pdb`). A patch may write through those names on Windows: cargo would link them to the patched
/// output anyway. Empty for other outputs.
pub fn cargo_uplift(output: &Path) -> Vec<PathBuf> {
    let (Some(parent), Some(name)) = (output.parent(), output.file_name()) else {
        return Vec::new();
    };
    if parent.file_name().is_some_and(|dir| dir == "deps") {
        return parent.parent().map(|profile| profile.join(name)).into_iter().collect();
    }
    // `out` in `<hash>` in `<package>` in `build` in the profile directory.
    let mut up = parent.ancestors();
    let (Some(out), Some(_hash), Some(_package), Some(build), Some(profile)) =
        (up.next(), up.next(), up.next(), up.next(), up.next())
    else {
        return Vec::new();
    };
    if out.file_name().is_none_or(|dir| dir != "out") || build.file_name().is_none_or(|dir| dir != "build") {
        return Vec::new();
    }
    let mut names = vec![profile.join(name)];
    // Each name once: the hard-link count is checked against the matches.
    if let Some(hyphenated) = name.to_str().map(|name| name.replace('_', "-")).filter(|n| n.as_str() != name) {
        names.push(profile.join(hyphenated));
    }
    names
}

/// The relink cache of `output` when nothing names one, unless a device or
/// FIFO sits where it would go.
///
/// An output in a directory marked as a cache (`CACHEDIR.TAG`: Cargo marks
/// `target/`) keeps it beside itself, in `.<output>.bald-cache.d/`: a build
/// tool owns that directory and removes it whole, and rustc's links restore
/// the output rustc deleted from a copy kept there, by a rename or clone
/// that needs the same file system. Any other output's cache is in the
/// user's cache directory ([`user_cache_path`]): a build directory then
/// holds only the files a link was asked for (elfutils' tests `rmdir` the
/// directory they linked in, configure scripts remove `conftest*`).
pub fn default_cache_path(output: &Path) -> Option<PathBuf> {
    if in_cache_directory(output) { beside_cache_path(output) } else { user_cache_path(output) }
}

/// The directory [`default_cache_path`] puts `output`'s cache in, whatever
/// is there now.
pub fn default_cache_directory(output: &Path) -> Option<PathBuf> {
    if in_cache_directory(output) {
        let name = output.file_name()?;
        let parent = output.parent()?;
        let unit = parent.parent().filter(|unit| parent.file_name() == Some(OsStr::new("out")) && cargo_unit(unit));
        Some(unit.unwrap_or(parent).join(cache_directory_name(name)))
    } else {
        let output = std::path::absolute(output).ok()?;
        Some(user_links()?.join(entry_name(&output, output.file_name()?)))
    }
}

/// `.<output>.bald-cache.d/<name>.bald-cache` beside `output`. In a Cargo
/// unit the directory lives one level above `out/`. The cache and the side
/// files named after it (a dozen of them, each written to a temporary and
/// renamed) have a directory of their own: in the output's, a parallel
/// build's links queued on its lock (Firedancer's 497 links at -j96 took
/// 1.29 s instead of 0.92).
pub fn beside_cache_path(output: &Path) -> Option<PathBuf> {
    let name = output.file_name()?;
    let parent = output.parent()?;
    let unit = parent.parent().filter(|unit| parent.file_name() == Some(OsStr::new("out")) && cargo_unit(unit));
    let directory = unit.unwrap_or(parent).join(cache_directory_name(name));
    let mut file = name.to_owned();
    file.push(".bald-cache");
    let path = directory.join(file);
    let holds_directory = std::fs::metadata(&directory).ok().is_none_or(|metadata| metadata.is_dir());
    (holds_directory && holds_cache(&path)).then_some(path)
}

/// `<user cache>/bald/links/<hash>-<name>/<name>.bald-cache`, the hash
/// being of `output`'s absolute path; `None` with no user cache directory.
pub fn user_cache_path(output: &Path) -> Option<PathBuf> {
    user_cache_path_in(&user_links()?, output)
}

fn user_cache_path_in(links: &Path, output: &Path) -> Option<PathBuf> {
    let output = std::path::absolute(output).ok()?;
    let name = output.file_name()?;
    let directory = links.join(entry_name(&output, name));
    let mut file = name.to_owned();
    file.push(".bald-cache");
    let path = directory.join(file);
    let holds_directory = std::fs::metadata(&directory).ok().is_none_or(|metadata| metadata.is_dir());
    (holds_directory && holds_cache(&path)).then_some(path)
}

/// Where the user cache keeps one directory per output.
fn user_links() -> Option<PathBuf> {
    Some(user_cache_root()?.join("bald").join(LINKS))
}

const LINKS: &str = "links";

/// The directory of an output's entry: a hash of the absolute path (FNV-1a,
/// stable across builds of bald) and, to find one by eye, the name's start.
fn entry_name(output: &Path, name: &OsStr) -> OsString {
    let hash = output
        .as_os_str()
        .as_encoded_bytes()
        .iter()
        .fold(0xcbf2_9ce4_8422_2325_u64, |hash, &byte| (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3));
    let readable: String = name.to_string_lossy().chars().take(48).collect();
    OsString::from(format!("{hash:016x}-{readable}"))
}

/// Whether `output` is under a directory marked with `CACHEDIR.TAG`, within
/// the depth of Cargo's layouts (`target/<triple>/<profile>/build/<package>/
/// <unit>/out/<file>`), or in one of Cargo's own. Remembered for the last directory asked about: a
/// link asks several times.
fn in_cache_directory(output: &Path) -> bool {
    static LAST: bald_par::Mutex<Option<(PathBuf, bool)>> = bald_par::Mutex::new(None);
    let Some(parent) = std::path::absolute(output).ok().and_then(|output| output.parent().map(Path::to_path_buf))
    else {
        return false;
    };
    if let Some(tagged) =
        LAST.with(|last| last.as_ref().filter(|(directory, _)| *directory == parent).map(|last| last.1))
    {
        return tagged;
    }
    let tagged = parent.ancestors().take(8).any(|directory| {
        std::fs::symlink_metadata(directory.join("CACHEDIR.TAG")).is_ok_and(|metadata| metadata.is_file())
    }) || in_cargo_profile(&parent);
    LAST.with(|last| *last = Some((parent, tagged)));
    tagged
}

/// Whether outputs in `parent` are in a profile directory of Cargo's
/// (`target/debug/`). Cargo marks only a target directory that it made, not
/// one that was there, such as an empty volume. It locks each profile
/// directory with a file, which is looked for only beside the directories
/// that Cargo links in, so other outputs cost nothing.
fn in_cargo_profile(parent: &Path) -> bool {
    let links_in = |directory: &&Path| {
        directory.file_name().is_some_and(|name| ["deps", "build", "examples"].iter().any(|&own| name == own))
    };
    let locked = |profile: &Path| [".cargo-lock", ".cargo-build-lock"].iter().any(|name| profile.join(name).is_file());
    parent.ancestors().take(4).filter(links_in).filter_map(Path::parent).any(locked)
}

/// Make the directory of `cache`, a [`default_cache_path`] of `output`, if
/// it is missing. Its first link also removes what an older bald kept
/// beside the output, which no link reads any more; in the user cache, it
/// records which output the entry is for and now and then drops entries no
/// link has used for long ([`sweep`]). Another cache is left alone. Best
/// effort.
pub fn prepare_cache_directory(cache: &Path, output: &Path) {
    let Some(directory) = cache.parent() else {
        return;
    };
    if directory.parent().is_some_and(is_links) {
        return prepare_user_entry(directory, output);
    }
    let Some(name) = directory.file_name().and_then(OsStr::to_str).and_then(cache_directory_output) else {
        return;
    };
    // Looked up first: making a directory locks its parent, and the links
    // of a parallel build share that.
    if std::fs::symlink_metadata(directory).is_ok() || std::fs::create_dir(directory).is_err() {
        return;
    }
    let parent = directory.parent().filter(|parent| !parent.as_os_str().is_empty()).unwrap_or(Path::new("."));
    // The old caches of Cargo's unit outputs lived inside out/. Files at
    // the unit root are not ours to migrate.
    if !cargo_unit(parent) {
        remove_older_layouts(parent, name, directory.file_name());
    }
}

/// Whether `links` is the user cache's directory of entries.
fn is_links(links: &Path) -> bool {
    links.file_name() == Some(OsStr::new(LINKS))
        && links.parent().and_then(Path::file_name) == Some(OsStr::new("bald"))
        && user_links().is_some_and(|expected| expected == links)
}

fn prepare_user_entry(directory: &Path, output: &Path) {
    if std::fs::symlink_metadata(directory).is_ok() {
        return;
    }
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt as _;
        // Private to the user, as the rest of bald's cache directory.
        builder.mode(0o700);
    }
    let Some(links) = directory.parent() else {
        return;
    };
    if builder.create(links).is_err() || std::fs::create_dir(directory).is_err() {
        return;
    }
    let Ok(output) = std::path::absolute(output) else {
        return;
    };
    // A path that is not Unicode is noted lossily: its entry then reads as
    // orphaned, and goes after a day unused, as a cache may.
    let _ = std::fs::write(directory.join(OUTPUT_NOTE), output.to_string_lossy().as_bytes());
    // The cache an earlier bald kept beside this output.
    if let (Some(parent), Some(name)) = (output.parent(), output.file_name().and_then(OsStr::to_str)) {
        let beside = parent.join(cache_directory_name(OsStr::new(name)));
        if std::fs::symlink_metadata(beside.join(format!("{name}.bald-cache"))).is_ok_and(|m| m.is_file()) {
            let _ = std::fs::remove_dir_all(beside);
        }
        remove_older_layouts(parent, name, None);
    }
}

/// Drop, at most once an hour, the user cache entries of outputs gone for a
/// day and then the least recently used beyond the budget, keeping
/// `cache`'s. It reads every entry: run it off the link's critical path.
pub fn sweep_user_cache(cache: &Path) {
    if let Some(entry) = cache.parent()
        && let Some(links) = entry.parent().filter(|links| is_links(links))
    {
        sweep(links, entry, SystemTime::now());
    }
}

/// The file in a user cache entry naming its output's absolute path.
const OUTPUT_NOTE: &str = "output";

/// What an older bald kept beside `output` in `parent`: the directory named
/// `<output>.bald-cache.d`, and `<output>.bald-cache` with the side files
/// named after it, but for `keep` (the directory just made).
fn remove_older_layouts(parent: &Path, output: &str, keep: Option<&OsStr>) {
    let older = parent.join(format!("{output}{CACHE_DIRECTORY_SUFFIX}"));
    if std::fs::symlink_metadata(older.join(format!("{output}.bald-cache"))).is_ok_and(|m| m.is_file()) {
        let _ = std::fs::remove_dir_all(older);
    }
    let earlier = format!("{output}.bald-cache");
    if !std::fs::symlink_metadata(parent.join(&earlier)).is_ok_and(|metadata| metadata.is_file()) {
        return;
    }
    let Ok(entries) = std::fs::read_dir(parent) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        // A WebAssembly link's recording lock stays: another link may hold it.
        let side = name.strip_prefix(&earlier).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
        if !side || name.ends_with(".lock") || keep.is_some_and(|keep| keep == name) {
            continue;
        }
        let path = entry.path();
        let _ = if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
            std::fs::remove_dir_all(path)
        } else {
            std::fs::remove_file(path)
        };
    }
}

/// What the user cache's entries may take together before the least
/// recently used go. A C or C++ program's cache is tens of megabytes (a
/// debug build of Mold's: 141 MB); Rust's, with the copy of the output,
/// stay in Cargo's `target/`.
const BUDGET: u64 = 10 << 30;
/// How often a link that makes a new entry looks over the others.
const SWEEP_INTERVAL: Duration = Duration::from_secs(60 * 60);
/// An entry used this recently stays whatever the budget.
const RECENT: Duration = Duration::from_secs(60 * 60);
/// An entry whose output is gone stays this long (a clean build removes
/// the output and links it again soon after).
const ORPHANED: Duration = Duration::from_secs(24 * 60 * 60);
/// How long one sweep may take: a link that does not fork waits for it, and a
/// cold disk reads only some thousands of entries a second.
const SWEEP_TIME: Duration = Duration::from_secs(1);

/// Keep the common case to a single metadata lookup. When two links
/// see an old stamp, only the one that claims it should walk the cache.
fn claim_sweep(links: &Path, now: SystemTime) -> Option<std::fs::File> {
    let stamp = links.join(".swept");
    // Either way round: `now` can be behind the clock of a network file system.
    let recent = |then| now.duration_since(then).unwrap_or_else(|ahead| ahead.duration()) < SWEEP_INTERVAL;
    if std::fs::metadata(&stamp).and_then(|m| m.modified()).is_ok_and(recent) {
        return None;
    }
    let (file, new) = match std::fs::File::options().write(true).open(&stamp) {
        Ok(file) => (file, false),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (std::fs::File::create_new(stamp).ok()?, true),
        Err(_) => return None,
    };
    // Do not wait for another link. Keep best-effort sweeping on file
    // systems that do not support advisory locks.
    if matches!(file.try_lock(), Err(std::fs::TryLockError::WouldBlock)) {
        return None;
    }
    // A previous sweep may already have finished since the first check.
    if !new && file.metadata().and_then(|m| m.modified()).is_ok_and(recent) {
        return None;
    }
    // Use this process's clock even when the file system's differs.
    if file.set_modified(now).is_err() {
        let _ = file.set_len(0);
    }
    Some(file)
}

/// Drop the entries of outputs gone for a day, then the least recently
/// used until the rest fit [`BUDGET`]; at most once an [`SWEEP_INTERVAL`],
/// and never `keep` or an entry used within [`RECENT`]. The copy of an
/// output that has been gone for longer than that goes too: the build that
/// deletes it before each link makes it again at once, so this one was
/// cleaned, or its directory deleted. A sweep that runs out of [`SWEEP_TIME`]
/// leaves the rest to later ones.
fn sweep(links: &Path, keep: &Path, now: SystemTime) {
    let Some(stamp) = claim_sweep(links, now) else { return };
    let started = Instant::now();
    sweep_entries(links, keep, now, || started.elapsed() >= SWEEP_TIME);
    // A concurrent fork may still have the open file until exec.
    let _ = stamp.unlock();
}

fn sweep_entries(links: &Path, keep: &Path, now: SystemTime, mut out_of_time: impl FnMut() -> bool) {
    let Ok(entries) = std::fs::read_dir(links) else {
        return;
    };
    let mut entries: Vec<_> = entries.flatten().collect();
    if entries.is_empty() {
        return;
    }
    // Start elsewhere each time, so that sweeps cut short reach every entry.
    let start = now.duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default().as_micros() % entries.len() as u128;
    entries.rotate_left(start as usize);
    let all = entries.len() as u64;
    let mut seen = 0;
    let age = |used: SystemTime| now.duration_since(used).unwrap_or_default();
    let mut kept = Vec::new();
    for entry in entries {
        if out_of_time() {
            break;
        }
        seen += 1;
        let path = entry.path();
        if path == keep || !entry.file_type().is_ok_and(|kind| kind.is_dir()) {
            continue;
        }
        let (mut bytes, used, has_copy) = usage(&path);
        // A missing output can only cost this entry its retained copy
        // after an hour, or the whole entry after a day.
        if age(used) > RECENT
            && (has_copy || age(used) > ORPHANED)
            && let Ok(output) = std::fs::read_to_string(path.join(OUTPUT_NOTE))
            && std::fs::symlink_metadata(output).is_err()
        {
            if age(used) > ORPHANED {
                let _ = std::fs::remove_dir_all(&path);
                continue;
            }
            bytes = bytes.saturating_sub(remove_output_copies(&path));
        }
        kept.push((used, bytes, path));
    }
    let mut total: u64 = kept.iter().map(|(_, bytes, _)| bytes).sum::<u64>() + usage(keep).0;
    // The entries seen may take their share of the budget, but one large entry
    // among a few seen says little about the rest.
    let share = (u128::from(BUDGET / 4 * 3) * u128::from(seen) / u128::from(all)) as u64;
    let budget = if seen == all { share } else { share.max(BUDGET / 2) };
    if total <= budget {
        return;
    }
    kept.sort_unstable_by_key(|(used, ..)| *used);
    for (used, bytes, path) in kept {
        if total <= budget || age(used) <= RECENT || out_of_time() {
            break;
        }
        if std::fs::remove_dir_all(&path).is_ok() {
            total -= bytes;
        }
    }
}

/// What a cache's side file with the copy of its output adds to its name
/// (`bald_output_retain::path_beside`).
const OUTPUT_COPY: &str = ".bald-cache.output";

/// Remove the copy of an output from its `entry`: its bytes.
fn remove_output_copies(entry: &Path) -> u64 {
    let Ok(files) = std::fs::read_dir(entry) else {
        return 0;
    };
    let copies = files.flatten().filter(|file| file.file_name().as_encoded_bytes().ends_with(OUTPUT_COPY.as_bytes()));
    copies
        .filter_map(|copy| {
            let bytes = copy.metadata().ok()?.len();
            std::fs::remove_file(copy.path()).ok().map(|()| bytes)
        })
        .sum()
}

/// An entry's bytes, last write and whether it may have a retained output.
fn usage(entry_path: &Path) -> (u64, SystemTime, bool) {
    let mut has_copy = false;
    let mut bytes = 0;
    let mut used = SystemTime::UNIX_EPOCH;
    let mut pending = vec![entry_path.to_path_buf()];
    while let Some(directory) = pending.pop() {
        let Ok(entries) = std::fs::read_dir(&directory) else {
            continue;
        };
        for entry in entries.flatten() {
            if !has_copy && directory.as_os_str() == entry_path.as_os_str() {
                has_copy = entry.file_name().as_encoded_bytes().ends_with(OUTPUT_COPY.as_bytes());
            }
            let Ok(metadata) = entry.metadata() else {
                continue;
            };
            if metadata.is_dir() {
                pending.push(entry.path());
            } else {
                bytes += metadata.len();
                used = used.max(metadata.modified().unwrap_or(SystemTime::UNIX_EPOCH));
            }
        }
    }
    (bytes, used, has_copy)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cargo_uplifts_binaries_to_the_profile_directory() {
        let uplift = |output: &str| cargo_uplift(Path::new(output));
        assert_eq!(uplift("target/debug/deps/my_app.wasm"), [Path::new("target/debug/my_app.wasm")]);
        assert_eq!(
            uplift("target/debug/build/my-app/0123456789abcdef/out/my_app.wasm"),
            [Path::new("target/debug/my_app.wasm"), Path::new("target/debug/my-app.wasm")]
        );
        assert!(uplift("out/app.wasm").is_empty() && uplift("a/b/c/d/out/app.wasm").is_empty());
    }

    #[test]
    fn cargo_cache_survives_recreating_the_unit_output_directory() {
        let root = tempfile_directory("bald-cargo-unit");
        std::fs::create_dir_all(root.join("target")).unwrap();
        std::fs::write(root.join("target/CACHEDIR.TAG"), b"Signature: 8a477f597d28d172789f06886806bc55").unwrap();
        let unit = root.join("target/custom/build/demo/0123456789abcdef");
        let out = unit.join("out");
        std::fs::create_dir_all(&out).unwrap();
        let cache = default_cache_path(&out.join("demo")).unwrap();
        assert_eq!(cache, unit.join(".demo.bald-cache.d/demo.bald-cache"));
        let unrelated = unit.join("demo.bald-cache");
        std::fs::write(&unrelated, b"unrelated").unwrap();
        prepare_cache_directory(&cache, &out.join("demo"));
        std::fs::write(&cache, b"state").unwrap();
        std::fs::remove_dir_all(&out).unwrap();
        std::fs::create_dir(&out).unwrap();
        assert_eq!(std::fs::read(default_cache_path(&out.join("demo")).unwrap()).unwrap(), b"state");
        assert!(unrelated.is_file());
        for path in ["target/build/demo/short/out/demo", "target/tmp/demo/0123456789abcdef/out/demo"] {
            let output = root.join(path);
            assert_eq!(
                default_cache_path(&output).unwrap(),
                output.parent().unwrap().join(".demo.bald-cache.d/demo.bald-cache")
            );
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn cargos_directories_need_no_tag() {
        let root = tempfile_directory("bald-cargo-untagged");
        for (profile, lock) in [("target/debug", ".cargo-lock"), ("made/x/release", ".cargo-build-lock")] {
            let profile = root.join(profile);
            let outputs = [
                "deps/app",
                "examples/app",
                "build/app-0123456789abcdef/build-script-build",
                "build/app/0123456789abcdef/out/app",
            ];
            for output in outputs {
                std::fs::create_dir_all(profile.join(output).parent().unwrap()).unwrap();
            }
            assert!(outputs.iter().all(|output| !in_cargo_profile(profile.join(output).parent().unwrap())));
            std::fs::write(profile.join(lock), b"").unwrap();
            for output in outputs {
                let output = profile.join(output);
                assert_eq!(default_cache_path(&output), beside_cache_path(&output), "{}", output.display());
            }
            assert!(!in_cargo_profile(&profile) && !in_cargo_profile(&profile.join("other")));
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_device_or_fifo_beside_the_output_disables_the_default_cache() {
        let directory = std::env::temp_dir().join(format!("bald-default-cache-fifo-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("CACHEDIR.TAG"), b"").unwrap();
        let output = directory.join("out");
        assert_eq!(default_cache_path(&output), Some(directory.join(".out.bald-cache.d/out.bald-cache")));
        let made = std::process::Command::new("mkfifo")
            .arg(directory.join(".out.bald-cache.d"))
            .status()
            .is_ok_and(|status| status.success());
        if made {
            assert_eq!(default_cache_path(&output), None);
        }
        std::fs::remove_dir_all(&directory).unwrap();
    }

    #[test]
    fn the_first_link_with_a_cache_directory_removes_the_earlier_layouts_files() {
        let directory = tempfile_directory("bald-default-cache-directory");
        std::fs::write(directory.join("CACHEDIR.TAG"), b"").unwrap();
        let at = |name: &str| directory.join(name);
        for name in [
            "out",
            "out.bald-cache",
            "out.bald-cache.elf-churn",
            "out.bald-cache.lock",
            "other.bald-cache",
            "out.bald-cachex",
        ] {
            std::fs::write(at(name), b"x").unwrap();
        }
        std::fs::create_dir(at("out.bald-cache.thinlto")).unwrap();
        // The directory before its name had a leading dot.
        std::fs::create_dir(at("out.bald-cache.d")).unwrap();
        std::fs::write(at("out.bald-cache.d/out.bald-cache"), b"x").unwrap();
        let cache = default_cache_path(&at("out")).unwrap();
        prepare_cache_directory(&cache, &at("out"));
        assert!(at(".out.bald-cache.d").is_dir());
        assert!(!at("out.bald-cache.d").exists());
        for (name, kept) in [
            ("out", true),
            ("out.bald-cache", false),
            ("out.bald-cache.elf-churn", false),
            ("out.bald-cache.thinlto", false),
            ("out.bald-cache.lock", true),
            ("other.bald-cache", true),
            ("out.bald-cachex", true),
        ] {
            assert_eq!(at(name).exists(), kept, "{name}");
        }
        // A directory already made is left as it is.
        std::fs::write(cache.with_extension("bald-cache.elf-churn"), b"x").unwrap();
        prepare_cache_directory(&cache, &at("out"));
        assert!(cache.with_extension("bald-cache.elf-churn").exists());
        std::fs::remove_dir_all(&directory).unwrap();
    }

    #[test]
    fn an_output_outside_a_cache_directory_keeps_its_cache_in_the_user_cache() {
        let root = tempfile_directory("bald-user-cache");
        let links = root.join("home/.cache/bald/links");
        let build = root.join("build");
        std::fs::create_dir_all(&build).unwrap();
        let output = build.join("a.out");
        let cache = user_cache_path_in(&links, &output).unwrap();
        assert_eq!(cache.file_name().unwrap(), "a.out.bald-cache");
        assert!(cache.parent().unwrap().file_name().unwrap().to_str().unwrap().ends_with("-a.out"));
        assert_ne!(user_cache_path_in(&links, &root.join("other/a.out")), Some(cache.clone()));
        // An earlier bald's cache beside the output goes with the first link.
        std::fs::create_dir(build.join(".a.out.bald-cache.d")).unwrap();
        std::fs::write(build.join(".a.out.bald-cache.d/a.out.bald-cache"), b"x").unwrap();
        prepare_user_entry(cache.parent().unwrap(), &output);
        assert_eq!(
            std::fs::read_to_string(cache.parent().unwrap().join(OUTPUT_NOTE)).unwrap(),
            output.to_str().unwrap()
        );
        assert!(!build.join(".a.out.bald-cache.d").exists());
        assert_eq!(std::fs::read_dir(&build).unwrap().count(), 0);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_second_sweep_does_not_run_while_the_first_holds_the_stamp() {
        let root = tempfile_directory("bald-cache-sweep-lock");
        let links = root.join("links");
        let orphan = links.join("orphan");
        std::fs::create_dir_all(&orphan).unwrap();
        let now = SystemTime::now();
        let old = now - ORPHANED - SWEEP_INTERVAL;
        let note = orphan.join(OUTPUT_NOTE);
        std::fs::write(&note, root.join("absent").to_string_lossy().as_bytes()).unwrap();
        std::fs::File::options().write(true).open(&note).unwrap().set_modified(old).unwrap();
        let stamp = std::fs::File::create(links.join(".swept")).unwrap();
        stamp.set_modified(old).unwrap();
        stamp.try_lock().unwrap();
        sweep(&links, &links.join("keep"), now);
        assert!(note.exists());
        stamp.unlock().unwrap();
        drop(stamp);
        sweep(&links, &links.join("keep"), now);
        assert!(!orphan.exists());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn the_sweep_drops_orphans_then_the_least_recently_used() {
        let root = tempfile_directory("bald-user-cache-sweep");
        let links = root.join("links");
        let now = SystemTime::now();
        let day = Duration::from_secs(24 * 60 * 60);
        let entry = |name: &str, output: &Path, bytes: u64, age: Duration| {
            let directory = links.join(name);
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(directory.join(OUTPUT_NOTE), output.to_str().unwrap()).unwrap();
            let file = std::fs::File::create(directory.join("x.bald-cache")).unwrap();
            file.set_len(bytes).unwrap();
            file.set_modified(now - age).unwrap();
            let note = std::fs::File::options().write(true).open(directory.join(OUTPUT_NOTE)).unwrap();
            note.set_modified(now - age).unwrap();
            directory
        };
        let present = root.join("present");
        std::fs::write(&present, b"").unwrap();
        let orphan = entry("orphan", &root.join("gone"), 1, 2 * day);
        let fresh_orphan = entry("fresh-orphan", &root.join("gone"), 1, Duration::from_secs(60));
        let oldest = entry("oldest", &present, BUDGET / 2, 3 * day);
        let older = entry("older", &present, BUDGET / 2, 2 * day);
        let recent = entry("recent", &present, BUDGET / 2, Duration::from_secs(60));
        let new = entry("new", &present, 1, Duration::ZERO);
        let copy_in = |entry: &Path, age: Duration| {
            let copy = entry.join("x.bald-cache.output");
            std::fs::File::create(&copy).unwrap().set_modified(now - age).unwrap();
            copy
        };
        let hours = Duration::from_secs(2 * 60 * 60);
        let cleaned = entry("cleaned", &root.join("gone"), 1, hours);
        let (stale, linking, used) = (copy_in(&cleaned, hours), copy_in(&fresh_orphan, hours), copy_in(&recent, hours));
        sweep(&links, &new, now);
        // An output deleted for good leaves no copy after an hour; its cache stays the day.
        assert!(!stale.exists() && cleaned.exists());
        assert!(linking.exists() && used.exists());
        assert!(!orphan.exists());
        assert!(fresh_orphan.exists());
        assert!(!oldest.exists());
        assert!(!older.exists());
        assert!(recent.exists() && new.exists());
        // Not again within the hour.
        let again = entry("again", &root.join("gone"), 1, 2 * day);
        // The first sweep wrote its stamp after `now` was read.
        sweep(&links, &new, now + Duration::from_secs(60));
        assert!(again.exists());
        // Nor when the link's clock is far behind the file system's.
        let behind = now - 300 * day;
        sweep(&links, &new, behind);
        let again = entry("again", &root.join("gone"), 1, 302 * day);
        sweep(&links, &new, behind);
        assert!(again.exists());
        sweep(&links, &new, now);
        assert!(!again.exists());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn sweeps_cut_short_reach_every_entry_in_turn() {
        let root = tempfile_directory("bald-user-cache-short-sweep");
        let links = root.join("links");
        let now = SystemTime::UNIX_EPOCH + Duration::from_secs(400 * 24 * 60 * 60);
        for index in 0..50 {
            let directory = links.join(format!("entry{index}"));
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(directory.join(OUTPUT_NOTE), root.join("gone").to_str().unwrap()).unwrap();
            let note = std::fs::File::options().write(true).open(directory.join(OUTPUT_NOTE)).unwrap();
            note.set_modified(SystemTime::UNIX_EPOCH).unwrap();
        }
        let left = || std::fs::read_dir(&links).unwrap().count();
        let sweep_some = |micros, some: u32| {
            let mut asked = 0;
            sweep_entries(&links, &links.join("keep"), now + Duration::from_micros(micros), || {
                asked += 1;
                asked > some
            });
        };
        sweep_some(0, 0);
        assert_eq!(left(), 50);
        // Each short sweep looks at the entries from its own start on.
        sweep_some(7, 5);
        assert_eq!(left(), 45);
        // What stays at the front does not hide the rest.
        for entry in std::fs::read_dir(&links).unwrap().take(10) {
            std::fs::write(entry.unwrap().path().join(OUTPUT_NOTE), root.to_str().unwrap()).unwrap();
        }
        for micros in 0..200 {
            sweep_some(micros, 5);
        }
        assert_eq!(left(), 10);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn the_scripts_helper_finds_the_same_directories() {
        let helper = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/bald_cache_dir.py");
        let root = tempfile_directory("bald-cache-helper");
        let tagged = root.join("target/debug/build/demo/0123456789abcdef/out");
        std::fs::create_dir_all(&tagged).unwrap();
        std::fs::write(root.join("target/CACHEDIR.TAG"), b"").unwrap();
        std::fs::create_dir_all(root.join("untagged/debug/deps")).unwrap();
        std::fs::write(root.join("untagged/debug/.cargo-lock"), b"").unwrap();
        let long = "n".repeat(60);
        let outputs = [
            root.join("plain/a.out"),
            root.join("plain/../x/./lib.so"),
            root.join(format!("plain/{long}")),
            root.join("target/debug/app"),
            tagged.join("demo"),
            root.join("untagged/debug/deps/demo"),
            root.join("untagged/debug/demo"),
        ];
        let users = root.join("user");
        let output = std::process::Command::new("python3")
            .arg(&helper)
            .args(&outputs)
            .env("BALD_INTERNAL_USER_CACHE", &users)
            .output();
        let Some(output) = output.ok().filter(|output| output.status.success()) else {
            eprintln!("skipping: python3 cannot run {}", helper.display());
            return;
        };
        let printed: Vec<PathBuf> = String::from_utf8(output.stdout).unwrap().lines().map(PathBuf::from).collect();
        let expected: Vec<PathBuf> = outputs
            .iter()
            .map(|output| {
                if in_cache_directory(output) {
                    default_cache_directory(output).unwrap()
                } else {
                    let output = std::path::absolute(output).unwrap();
                    users.join("bald").join(LINKS).join(entry_name(&output, output.file_name().unwrap()))
                }
            })
            .collect();
        assert_eq!(printed, expected);
        std::fs::remove_dir_all(root).unwrap();
    }

    fn tempfile_directory(name: &str) -> PathBuf {
        let directory = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        directory
    }
}
