//! Builds that delete their output before each link: noticing them, and
//! deciding whether the next link gets a copy to patch.

pub mod copies;

use bald_args_types::Args;
use bald_input_cache_state::CacheCommit;
use bald_input_format::InputFormat;
use copies::Copies;
use std::path::{Path, PathBuf};

/// The least output, as its last cold link left it, that is worth a copy.
/// Up to about here a patch of the copy takes longer than a full link, and
/// links with nothing changed gain 1-3 ms, for a copy of 5 MB or more: that
/// is what the room for patches takes even in a small output.
const LEAST: u64 = 1 << 20;

/// The note beside a cache that a link found its output deleted, as rustc
/// deletes a binary Cargo also names under `target/<profile>/` before each
/// link. Only such an output needs a copy kept beside its cache
/// (`bald_output_retain`) to patch from; rustc leaves test binaries where
/// they are, and copying them doubled what a `cargo test` build wrote.
fn deleted_note(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".output-deleted")
}

/// Note a deletion: an output gone though an earlier link left a cache or a
/// first-link mark beside it. From then on a copy of the output is kept.
///
/// An ELF link that no rustc drives keeps one as `bald_output_retain::apart`
/// does, of an output of some size ([`LEAST`]) and while that is of use
/// ([`copies`]). Libtool and Automake delete the output before every link. If
/// all of the build's own inputs are newer than the last link too, it was a
/// clean build: the next link may be the last, and whoever ran `make clean`
/// expects a fresh output, not the larger one that patches left. So nothing
/// is restored or kept then, and what was kept goes.
///
/// `first_mark` names the mark that an output's first link leaves beside a cache.
pub fn note(
    cache: CacheCommit<'_>,
    args: &Args<'_>,
    format: InputFormat,
    first_mark: &dyn Fn(&Path) -> PathBuf,
) -> Option<Copies> {
    let (output, path) = (cache.output_path()?, cache.cache_path()?);
    if std::fs::symlink_metadata(output).is_ok() {
        return None;
    }
    let inputs = || bald_fast_relink_probe::direct_input_paths(&args.common.inputs);
    let rustc = bald_output_retain::driven_by_rustc(inputs());
    let apart = !rustc
        && cfg!(target_os = "linux")
        && format == InputFormat::Elf
        && !args.common.relocatable
        && args.common.chroot.is_none()
        // `<name>.tmp`, renamed after each link, is patched where it went.
        && bald_output_renamed::previous(output).is_none_or(|renamed| std::fs::symlink_metadata(renamed).is_err());
    if !rustc && !apart {
        return None;
    }
    // While a copy is kept the mark is old, and the output has its room.
    if apart
        && !bald_output_retain::path_beside(path).exists()
        && left(&first_mark(path)).is_some_and(|size| size < LEAST)
    {
        return None;
    }
    let note = deleted_note(path);
    let noted = note.exists();
    let written = |path: &Path| std::fs::metadata(path).and_then(|metadata| metadata.modified()).ok();
    let linked = written(path).max(written(&first_mark(path)));
    let old = |input: &str| written(input.as_ref()).is_some_and(|written| Some(written) <= linked);
    if apart && !inputs().any(|input| builds_own(input, output) && old(input)) {
        if noted {
            let _ = std::fs::remove_file(note);
            bald_output_retain::forget(path);
        }
        return None;
    }
    if !noted {
        linked?;
        bald_input_cache_io::write_regular(&note, &[]).ok()?;
    }
    if apart { begin(cache, note, path) } else { None }
}

/// Have this link restore the copy and keep the next, unless it rests.
fn begin(cache: CacheCommit<'_>, note: PathBuf, path: &Path) -> Option<Copies> {
    let rollback = cache.read().rollback()?;
    let digests = bald_input_cache_state::output_digests(cache.read())?;
    let copies = Copies::begin(note, path)?;
    // The digest is what proves the copy.
    digests.require();
    rollback.keep_apart(true);
    Some(copies)
}

/// The size of the output that the last cold link left, which its mark begins
/// with. `None` if the build had moved the output before the mark was made.
fn left(first_mark: &Path) -> Option<u64> {
    let mark = bald_input_cache_io::read_regular(first_mark).ok()?;
    Some(u64::from_le_bytes(*mark.first_chunk()?))
}

/// Whether the build of `output` likely made `input`, rather than the
/// toolchain or a package (`crt1.o`, `/usr/lib/libz.so`).
fn builds_own(input: &str, output: &Path) -> bool {
    let input = Path::new(input);
    let below = |directory: Option<&Path>| directory.is_some_and(|directory| input.starts_with(directory));
    input.is_relative()
        || below(std::path::absolute(output).ok().as_deref().and_then(Path::parent))
        || below(std::env::current_dir().ok().as_deref())
}

/// Whether this link keeps a copy of its output for a build that deletes it.
pub fn keeps_apart(cache: CacheCommit<'_>) -> bool {
    cache.read().rollback().is_some_and(bald_output_renamed::Rollback::keeps_apart)
}

/// Whether a link keeps a copy of its output beside `cache`: once a link of
/// it found it deleted. Otherwise a copy an earlier link kept is dropped.
pub fn keeps_copy(cache: &Path) -> bool {
    deleted_note(cache).exists() || {
        bald_output_retain::forget(cache);
        false
    }
}
