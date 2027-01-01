//! A copy of an incremental link's output, kept beside its relink cache.
//!
//! rustc deletes its output before every link, so that a hard link cargo
//! made of it is not written through; a linker that patches its last
//! output then finds nothing to patch. The copy is a clone where the file
//! system has them, sharing the output's blocks, and the next link restores
//! it when the output is gone. On Windows it is a hard link: the output
//! keeps its identity, and a patch writes through to the uplifted copy cargo
//! is about to replace with the same bytes anyway.

use bald_binary_read::endian::{ByteOrder, Le};
#[cfg(target_os = "linux")]
pub mod apart;
pub mod digest;
#[cfg(target_os = "linux")]
mod seal;
pub mod snapshot;

use bald_cache_output_identity::CacheOutputIdentity;
use bald_input_cache_state::{CacheRead, mark_output_restored, output_restored};
use bald_output_renamed::Rollback;
use std::path::{Path, PathBuf};

const HAS_CLONE_BACKEND: bool = cfg!(any(target_vendor = "apple", windows, target_os = "linux"));

/// A read lease on a released output, taken while its build still waited.
#[cfg(target_os = "linux")]
type Lease = bald_output_lease::ReadLease;
#[cfg(not(target_os = "linux"))]
type Lease = std::convert::Infallible;

/// What a forked ELF link holds, from before it releases its build, for the
/// teardown's copy of the output.
pub enum Published {
    /// The output had no content seal: a copy, or a read lease to copy it under.
    Snapshot(Box<snapshot::Snapshot>),
    /// A read lease beside a sealed digest. While it holds, the output's
    /// identity alone confirms the seal (`bald_output_retain_sparse::Undisturbed`).
    #[cfg(target_os = "linux")]
    Leased(Lease),
    /// The output itself, to copy as [`apart`] does.
    #[cfg(target_os = "linux")]
    Apart(std::fs::File),
}

impl Published {
    pub fn method(&self) -> &'static str {
        match self {
            Self::Snapshot(snapshot) => snapshot.method(),
            #[cfg(target_os = "linux")]
            Self::Leased(_) => "read lease beside the seal",
            #[cfg(target_os = "linux")]
            Self::Apart(_) => "copy for a build that deletes its output",
        }
    }
}

/// Where the copy of the output a cache describes is kept.
pub fn path_beside(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".output")
}

#[cfg(target_vendor = "apple")]
fn clone(_par: &bald_par::Par, from: &Path, to: &Path) -> bool {
    use std::os::unix::ffi::OsStrExt as _;
    let (Ok(from), Ok(to)) =
        (std::ffi::CString::new(from.as_os_str().as_bytes()), std::ffi::CString::new(to.as_os_str().as_bytes()))
    else {
        return false;
    };
    // SAFETY: two NUL-terminated paths; clonefile reads them and copies
    // the file, its attributes included, sharing its blocks.
    unsafe { libc::clonefile(from.as_ptr(), to.as_ptr(), 0) == 0 }
}

#[cfg(windows)]
fn clone(_par: &bald_par::Par, from: &Path, to: &Path) -> bool {
    std::fs::hard_link(from, to).is_ok()
}

#[cfg(target_os = "linux")]
fn clone(par: &bald_par::Par, from: &Path, to: &Path) -> bool {
    clone_sealed(par, from, to, None, &[], false, None)
}

/// An independent copy keeping the source's modification time: the kept
/// copy's own stamp then guards it like any other. `seal` is the content
/// seal the link that released `from` published for it.
#[cfg(target_os = "linux")]
fn clone_sealed(
    par: &bald_par::Par,
    from: &Path,
    to: &Path,
    seal: Option<CacheOutputIdentity>,
    unwritten: &[(u64, u64)],
    links: bool,
    lease: Option<Lease>,
) -> bool {
    let copied = bald_output_retain_sparse::copy(par, from, to, seal, unwritten, links, lease);
    if copied.is_err() {
        let _ = std::fs::remove_file(to);
    }
    copied.is_ok()
}

/// Only Linux captures a published seal; elsewhere the copy needs none.
#[cfg(not(target_os = "linux"))]
fn clone_sealed(
    par: &bald_par::Par,
    from: &Path,
    to: &Path,
    _seal: Option<CacheOutputIdentity>,
    _unwritten: &[(u64, u64)],
    _links: bool,
    _lease: Option<Lease>,
) -> bool {
    clone(par, from, to)
}

#[cfg(not(any(target_vendor = "apple", windows, target_os = "linux")))]
fn clone(_par: &bald_par::Par, _from: &Path, _to: &Path) -> bool {
    false
}

/// Whether a link's direct inputs are rustc's: its per-link temporary
/// directory or codegen-unit objects. rustc deletes its output before every
/// link, so only these links need a kept copy to relink from.
pub fn driven_by_rustc<'a>(mut inputs: impl Iterator<Item = &'a str>) -> bool {
    inputs.any(|path| matches!(bald_input_name::stable_input_name(path), std::borrow::Cow::Owned(_)))
}

/// The kept copy's stamp: size, mtime, inode, device and ctime as cloned;
/// the ctime catches an edit that puts the mtime back. (Windows keeps none:
/// its copy is a hard link of the output, whose identity the cache checks.)
fn stamp(path: &Path) -> Option<[u8; 40]> {
    let metadata = std::fs::metadata(path).ok().filter(std::fs::Metadata::is_file)?;
    Some(metadata_stamp(&metadata))
}

fn metadata_stamp(metadata: &std::fs::Metadata) -> [u8; 40] {
    let identity = bald_input_name::metadata_identity(metadata);
    let mut bytes = [0u8; 40];
    for (i, value) in
        [identity.size, identity.mtime_ns, identity.inode, identity.device, bald_input_name::change_time_ns(metadata)]
            .into_iter()
            .enumerate()
    {
        Le::put_at::<u64>(&mut bytes, i * 8, value);
    }
    bytes
}

fn stamp_path(kept: &Path) -> PathBuf {
    let mut path = kept.as_os_str().to_owned();
    path.push(".stamp");
    PathBuf::from(path)
}

/// Copy `output` to `kept` and record the copy's stamp beside it.
/// `links`: the source may gain hard links (and so a new ctime) meanwhile.
fn keep<const LINKS: bool>(
    par: &bald_par::Par,
    output: &Path,
    kept: &Path,
    seal: Option<CacheOutputIdentity>,
    unwritten: &[(u64, u64)],
    lease: Option<Lease>,
) {
    keep_after::<LINKS>(par, output, kept, seal, unwritten, lease, false);
}

fn keep_after<const LINKS: bool>(
    par: &bald_par::Par,
    output: &Path,
    kept: &Path,
    seal: Option<CacheOutputIdentity>,
    unwritten: &[(u64, u64)],
    lease: Option<Lease>,
    restored: bool,
) {
    #[cfg(not(target_os = "linux"))]
    let _ = restored;
    // A null link leaves the output, or the copy restored from `kept`, as
    // it was; only Windows' hard link is free to remake.
    let previous = (!cfg!(windows) && intact(kept)).then(|| bald_input_cache_io::stat_path(kept)).flatten();
    if let Some((_, old)) = &previous
        && let Some((_, new)) = bald_input_cache_io::stat_path(output)
        && (old.size, old.mtime_ns) == (new.size, new.mtime_ns)
    {
        return;
    }
    // A patch leaves the hard link in place. Remade, it would move the change
    // time again, and the note below holds one move.
    let file = |path: &Path| bald_input_cache_io::stat_path(path).map(|(_, id)| (id.device, id.inode));
    if cfg!(windows) && file(kept).is_some_and(|id| file(output) == Some(id)) {
        bald_output_rename::remove_aside(kept);
        return;
    }
    let stamp_at = stamp_path(kept);
    bald_input_cache_io::spare_note::noting_kept(output, kept, || {
        let _ = std::fs::remove_file(&stamp_at);
        #[cfg(target_os = "linux")]
        let refreshed = seal.is_none()
            && unwritten.is_empty()
            && lease.is_none()
            && match previous {
                Some((old, _)) => bald_output_retain_sparse::refresh::copy(par, output, kept, &old, LINKS),
                None if restored => bald_output_retain_sparse::refresh::restored(par, output, kept, LINKS),
                None => Err(bald_failure::Failure::Unproven),
            }
            .is_ok();
        #[cfg(not(target_os = "linux"))]
        let refreshed = false;
        let copied = refreshed || {
            bald_output_rename::discard(kept);
            clone_sealed(par, output, kept, seal, unwritten, LINKS, lease)
        };
        if copied && !cfg!(windows) && !note_stamp(kept) {
            let _ = std::fs::remove_file(kept);
        }
    });
}

/// Whether `kept` is still the copy `keep` made. On Windows the copy is a
/// hard link of the output, which the cache's own checks prove.
fn intact(kept: &Path) -> bool {
    cfg!(windows) || std::fs::metadata(kept).is_ok_and(|metadata| sealed(kept, &metadata))
}

/// Whether `kept`, which `metadata` describes, has the stamp noted for it.
fn sealed(kept: &Path, metadata: &std::fs::Metadata) -> bool {
    metadata.is_file()
        && bald_input_cache_io::read_regular(&stamp_path(kept)).is_ok_and(|then| then == metadata_stamp(metadata))
}

/// Note the stamp of the file at `kept`.
fn note_stamp(kept: &Path) -> bool {
    stamp(kept).is_some_and(|bytes| bald_input_cache_io::write_regular(&stamp_path(kept), &bytes).is_ok())
}

/// Keep a copy of `output` beside `cache`, replacing any older one. Where
/// a copy would cost a full write, there is none.
pub fn retain(par: &bald_par::Par, output: &Path, cache: &Path) {
    retain_relinked::<false>(par, output, cache, false);
}

/// [`retain`] for an output a build tool hard-links as soon as the link is
/// done (cargo's uplift): the copy accepts a source whose ctime alone moved.
/// Size, mtime, inode and device must stay; there is no seal to check bytes.
pub fn retain_through_links(par: &bald_par::Par, output: &Path, cache: &Path) {
    retain_relinked::<true>(par, output, cache, false);
}

/// A restored output consumed the retained file. On Linux, keep a name
/// for this program so it can become the next independent copy once
/// the build has deleted it and no reader or other name remains.
/// `LINKS` accepts a source whose ctime moved as in [`retain_through_links`].
pub fn retain_relinked<const LINKS: bool>(par: &bald_par::Par, output: &Path, cache: &Path, restored: bool) {
    keep_after::<LINKS>(par, output, &path_beside(cache), None, &[], None, restored);
}

/// Whether the only other name of this output is its spare.
pub fn only_spare(output: &Path, cache: &Path, metadata: &std::fs::Metadata) -> bool {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt as _;
        metadata.nlink() == 2 && bald_output_spare::names(&bald_output_spare::beside(&path_beside(cache)), output)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (output, cache, metadata);
        false
    }
}

/// Before an in-place patch, drop only the extra name we made for this file.
/// The regular hard-link check still applies to every other name.
pub fn release_spare(output: &Path, cache: &Path) {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt as _;
        if std::fs::symlink_metadata(output).is_ok_and(|m| m.is_file() && m.nlink() > 1) {
            bald_output_spare::release(output, cache);
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (output, cache);
}

/// [`digest::retain_recorded`] as a forked link's teardown does it, with the
/// seal already read: the copy can then run beside the cache's writing.
/// `unwritten` are ranges the link left unwritten in the output, ascending.
pub fn retain_sealed(
    par: &bald_par::Par,
    output: &Path,
    cache: &Path,
    seal: Option<CacheOutputIdentity>,
    unwritten: &[(u64, u64)],
    published: Option<Published>,
) {
    let lease = match published {
        Some(Published::Snapshot(snapshot)) => {
            if snapshot.retain(cache, unwritten).is_err() {
                forget(cache);
            }
            return;
        }
        #[cfg(target_os = "linux")]
        Some(Published::Leased(lease)) => Some(lease),
        #[cfg(target_os = "linux")]
        Some(Published::Apart(source)) => {
            let _ = apart::retain(&source, cache, unwritten);
            return;
        }
        None => None,
    };
    keep::<false>(par, output, &path_beside(cache), seal, unwritten, lease);
}

/// Record the published output before releasing rustc/Cargo. Without a
/// content digest, a forked ELF link tries to snapshot the bytes now.
pub fn published(cache: bald_input_cache_state::CacheCommit<'_>, releasing: bool) -> Option<Published> {
    #[cfg(target_os = "linux")]
    {
        seal::published(cache, releasing)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (cache, releasing);
        None
    }
}

/// Put the kept copy back at `output`, which must be gone, if it is the
/// output the cache describes. Windows retains a hard link, so its file
/// identity must still be the recorded output's; clonefile copies on Apple
/// platforms instead have their own sealed stamp.
pub fn restore(
    par: &bald_par::Par,
    rollback: Option<&Rollback>,
    output: &Path,
    cache: &Path,
    expected: bald_input_name::MetadataIdentity,
) -> bool {
    std::fs::symlink_metadata(output).is_err() && restore_missing(par, rollback, output, cache, expected)
}

fn restore_missing(
    par: &bald_par::Par,
    rollback: Option<&Rollback>,
    output: &Path,
    cache: &Path,
    expected: bald_input_name::MetadataIdentity,
) -> bool {
    // Without a clone backend, none of the restoration probes can succeed.
    if !HAS_CLONE_BACKEND {
        return false;
    }
    let kept = path_beside(cache);
    let Some((metadata, identity)) = bald_input_cache_io::stat_path(&kept) else {
        return false;
    };
    metadata.is_file()
        && identity.size == expected.size
        && identity.mtime_ns == expected.mtime_ns
        && (!cfg!(windows) || identity == expected)
        && (cfg!(windows) || sealed(&kept, &metadata))
        && put_back(par, rollback, (&kept, &metadata), output)
}

/// Record a verified restore so subsequent proofs can reuse it.
pub fn restore_in_link(par: &bald_par::Par, link: CacheRead<'_>, output: &Path) -> bool {
    let (Some(cache), Some(loaded)) = (link.cache_path(), link.loaded()) else { return false };
    if link.output_path() != Some(output) {
        return false;
    }
    let recorded = loaded.output();
    let digests = bald_input_cache_state::output_digests(link);
    #[cfg(target_os = "linux")]
    if let Some(rollback) = link.rollback().filter(|rollback| rollback.keeps_apart()) {
        let restored = std::fs::symlink_metadata(output).is_err()
            && apart::restore(par, output, cache, recorded, digests)
                .is_some_and(|made| rollback.note_restored(bald_input_name::metadata_identity(&made)));
        if restored {
            mark_output_restored(link);
        }
        return restored;
    }
    if std::fs::symlink_metadata(output).is_ok() {
        return false;
    }
    let renamed = |rollback: &&Rollback| rollback.finds_renamed() && bald_output_renamed::previous(output).is_some();
    let restored = restore_missing(par, link.rollback(), output, cache, recorded.identity())
        || link.rollback().filter(renamed).is_some_and(|rollback| {
            rollback.restoring(output, || bald_output_renamed::checked(par, rollback, output, recorded, digests))
        });
    if restored {
        mark_output_restored(link);
    }
    restored
}

/// Whether this link restored `output`: a later proof in the same link then
/// knows the file there is the cached output, though a copy of it. Another
/// link in this process, even for the same output, does not.
pub fn restored(link: CacheRead<'_>, output: &Path) -> bool {
    output_restored(link, output)
}

/// Restore `kept` at `output`. Linux moves it there rather than copy the
/// whole output on the caller's path; the output then has one link, so a
/// full link may still rewrite it in place, and the deferred retain makes
/// the next copy.
///
/// If the link fails, `rollback` takes the output away again, or back.
#[cfg(target_os = "linux")]
fn put_back(
    par: &bald_par::Par,
    rollback: Option<&Rollback>,
    kept: (&Path, &std::fs::Metadata),
    output: &Path,
) -> bool {
    bald_retained_build_id::forget(kept.0);
    let _ = std::fs::remove_file(stamp_path(kept.0));
    bald_output_renamed::moving(rollback, kept, output, Some(note_stamp))
        || bald_output_renamed::restoring(rollback, output, || clone(par, kept.0, output))
}

#[cfg(not(target_os = "linux"))]
fn put_back(
    par: &bald_par::Par,
    rollback: Option<&Rollback>,
    (kept, _): (&Path, &std::fs::Metadata),
    output: &Path,
) -> bool {
    bald_output_renamed::restoring(rollback, output, || clone(par, kept, output))
}

/// Put the kept copy at `output`, which is gone, for a full link to write
/// over, whatever it holds: its pages are in memory, where a fresh file's
/// are yet to be made. rustc deletes its output before every link, and a
/// link no relink serves (another command line, another linker) then wrote
/// a 3 GB image in 1.4 s that it writes over a kept one in 0.9.
#[cfg(target_os = "linux")]
pub fn recycle(rollback: Option<&Rollback>, output: &Path, cache: &Path) -> bool {
    if std::fs::symlink_metadata(output).is_ok() {
        return false;
    }
    let kept = path_beside(cache);
    let Some(metadata) = std::fs::symlink_metadata(&kept).ok().filter(std::fs::Metadata::is_file) else {
        return false;
    };
    bald_retained_build_id::forget(&kept);
    let _ = std::fs::remove_file(stamp_path(&kept));
    bald_output_renamed::moving(rollback, (&kept, &metadata), output, None)
}

/// Drop the kept copy, when the cache it belongs to is no longer good.
pub fn forget(cache: &Path) {
    let kept = path_beside(cache);
    #[cfg(target_os = "linux")]
    let _ = std::fs::remove_file(bald_output_spare::beside(&kept));
    #[cfg(target_os = "linux")]
    bald_retained_build_id::forget(&kept);
    let _ = std::fs::remove_file(stamp_path(&kept));
    bald_output_rename::discard(&kept);
}

/// Keep a copy of a side output, such as a PDB, beside `cache` under `suffix`.
/// Cargo hard-links it as it does the output ([`retain_through_links`]).
pub fn retain_side(par: &bald_par::Par, output: &Path, cache: &Path, suffix: &str) {
    keep::<true>(par, output, &bald_input_cache_io::side_file(cache, suffix), None, &[], None);
}

/// Put a side output's kept copy back at `output` if it is gone. The caller
/// proves the result is the side output it recorded before using it.
pub fn restore_side(
    par: &bald_par::Par,
    rollback: Option<&Rollback>,
    output: &Path,
    cache: &Path,
    suffix: &str,
) -> bool {
    let kept = bald_input_cache_io::side_file(cache, suffix);
    HAS_CLONE_BACKEND
        && std::fs::symlink_metadata(output).is_err()
        && std::fs::metadata(&kept).is_ok_and(|metadata| {
            (cfg!(windows) || sealed(&kept, &metadata)) && put_back(par, rollback, (&kept, &metadata), output)
        })
}
