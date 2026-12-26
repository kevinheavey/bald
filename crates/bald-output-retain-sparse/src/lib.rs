//! Retain sparse image extents without writing their reserved zero-filled gaps.
#![cfg(target_os = "linux")]
use bald_cache_output_identity::CacheOutputIdentity;
use bald_input_name::metadata_identity;
use std::fs::{File, Metadata};
use std::io::{self, Seek as _};
use std::path::Path;

pub mod refresh;

const SPARSE_ABOVE: u64 = 16 << 20;

/// Copy `from` to `to`; `expected` is the seal its link published for it.
/// `extents` without the page-whole parts of `unwritten`, ascending ranges
/// the source holds only zeros in: the copy leaves them as holes.
pub fn written(extents: Vec<(u64, u64)>, unwritten: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut kept = Vec::with_capacity(extents.len() + unwritten.len());
    for (mut start, end) in extents {
        for &(from, to) in unwritten {
            let (from, to) = (from.next_multiple_of(4096), to & !4095);
            if from < to && from < end && start < to {
                if start < from {
                    kept.push((start, from));
                }
                start = to;
            }
        }
        if start < end {
            kept.push((start, end));
        }
    }
    kept
}

struct Spare<'a> {
    output: &'a Path,
    path: std::path::PathBuf,
}

impl<'a> Spare<'a> {
    fn beside_retained(output: &'a Path, retained: &Path) -> Self {
        Self { output, path: bald_output_spare::beside(retained) }
    }

    fn name(&self) {
        bald_output_spare::name(self.output, &self.path);
    }

    fn drop_old_name(&self) {
        bald_output_spare::drop_name(&self.path, self.output);
    }
}

/// Evidence that nothing but this link could have changed its output
/// between the seal it published and the end of a copy: the build still
/// waits on this process (it did not fork), or a read lease taken before the
/// build was released stayed unbroken. Only an unchanged identity backed by
/// one confirms a seal without reading the bytes: a writer can put the mtime
/// back, and an edit within the seal's clock tick leaves the ctime alone.
pub struct Undisturbed(());

impl Undisturbed {
    /// A link that did not fork: its build is released only when it exits.
    pub fn unforked() -> Option<Self> {
        (!bald_input_cache_io::output_digest::forked()).then_some(Self(()))
    }

    /// `lease` was taken on the output before the build was released; call
    /// once the copy is complete.
    pub fn leased(lease: bald_output_lease::ReadLease) -> Option<Self> {
        lease.finish().then_some(Self(()))
    }
}

/// `lease`: see [`Undisturbed`]. Without one, a seal is confirmed only by
/// the copy matching its digest.
pub fn copy(
    par: &bald_par::Par,
    from: &Path,
    to: &Path,
    expected: Option<CacheOutputIdentity>,
    unwritten: &[(u64, u64)],
    links: bool,
    lease: Option<bald_output_lease::ReadLease>,
) -> io::Result<()> {
    let mut lease = lease;
    // Taken once a copy is complete: a lease ends when it is asked.
    let mut undisturbed = move || Undisturbed::unforked().or_else(|| lease.take().and_then(Undisturbed::leased));
    let source = File::open(from)?;
    let before = source.metadata()?;
    if !before.is_file() {
        return Err(io::Error::other("output is not a regular file"));
    }
    let modified = before.modified()?;
    let has_digest = expected.and_then(|seal| seal.digest()).is_some();
    if !has_digest && expected.is_some_and(|seal| seal != CacheOutputIdentity::of(&before, metadata_identity(&before)))
    {
        return Err(io::Error::other("published output changed before retention"));
    }
    // io::copy can use copy_file_range, which also attempts a clone on ZFS.
    let buffered = bald_output_policy::on_zfs(&source);
    let mut copy_dense = || {
        // Use the descriptor already checked, including for the kernel's
        // copy_file_range fast path. The published name can be replaced.
        use std::os::unix::fs::OpenOptionsExt as _;
        let mut destination = File::options().write(true).create(true).truncate(true).mode(0o600).open(to)?;
        io::copy(&mut &source, &mut destination)?;
        verify(par, &source, &destination, &before, expected, links, undisturbed())?;
        destination.set_permissions(before.permissions())?;
        destination.set_modified(modified)
    };
    if !buffered && !has_digest && before.len() < SPARSE_ABOVE {
        return copy_dense();
    }
    let len = before.len();
    let extents = retained_extents(&source, len, unwritten, buffered);
    if !buffered && !has_digest && extents.as_slice() == [(0, len)] {
        (&mut &source).rewind()?; // Probing moved the offset; a dense copy reads from it.
        return copy_dense();
    }
    // The file the output before this one was, written over: a third of
    // what a new file costs (`bald_output_spare`). A forked link's parent
    // has gone, and cargo drops its name for the old output about now.
    let spare = Spare::beside_retained(from, to);
    if let Some(file) = claim_spare(&spare.path, &source, len) {
        // Only what the patch changed, where the link's record of the
        // output's digests tells that from what the file has.
        let id = expected.and_then(|seal| seal.digest()).and_then(|id| Some((id.build_id_at()? as usize, id.bytes())));
        let same = id.and_then(|(at, id)| bald_build_id_ledger::same(&to.with_extension(""), len as usize, (at, &id)));
        let piece = bald_build_id_ledger::PIECE;
        let mended =
            same.is_some_and(|same| bald_output_spare::mend(&source, &file, (&extents, len), piece, &same).is_ok());
        let filled = (if mended { Ok(()) } else { bald_output_spare::fill(&source, &file, &extents, len) })
            .and_then(|()| verify(par, &source, &file, &before, expected, links, undisturbed()))
            .and_then(|()| file.set_permissions(before.permissions()))
            .and_then(|()| file.set_modified(modified));
        drop(file);
        if filled.is_ok() && std::fs::rename(&spare.path, to).is_ok() {
            spare.name();
            return Ok(());
        }
    }
    spare.drop_old_name();
    let result = bald_atomic_write::replace_with(to, |destination| {
        // Preserve cheap extent sharing on file systems with reflinks.
        if buffered {
            bald_output_spare::fill(&source, destination, &extents, len)?;
        } else if clone_file(&source, destination).is_err() {
            // One thread: buffered writes to one file take its lock in turn,
            // and four threads copied no faster.
            for &(start, end) in &extents {
                copy_extent(&source, destination, start, end)?;
            }
            destination.set_len(before.len())?;
        }
        // A consumer may strip the released output. Kernel reads return errors
        // on truncation; never map that mutable source or certify a torn copy.
        verify(par, &source, destination, &before, expected, links, undisturbed())?;
        destination.set_permissions(before.permissions())?;
        destination.set_modified(modified)
    });
    if result.is_ok() && len >= bald_output_spare::LEAST {
        spare.name();
    }
    if !buffered
        && result.as_ref().is_err_and(|error| {
            matches!(error.raw_os_error(), Some(libc::EINVAL | libc::EXDEV | libc::ENOSYS | libc::EOPNOTSUPP))
        })
    {
        // Some kernels/file systems lack copy_file_range. Keep the ordinary
        // copy backend, whose own fallback can still retain this output.
        bald_atomic_write::replace_with(to, |destination| {
            // Read the same descriptor whose generation was captured above:
            // reopening the published path could read a different inode.
            let mut reader = &source;
            reader.rewind()?;
            io::copy(&mut reader, destination)?;
            verify(par, &source, destination, &before, expected, links, undisturbed())?;
            destination.set_permissions(before.permissions())?;
            destination.set_modified(modified)
        })
    } else {
        result
    }
}

pub fn reflink(source: &File, destination: &File) -> io::Result<()> {
    if bald_output_policy::on_zfs(source) {
        return Err(io::ErrorKind::Unsupported.into());
    }
    clone_file(source, destination)
}

fn clone_file(source: &File, destination: &File) -> io::Result<()> {
    #[cfg(not(any(target_arch = "sparc", target_arch = "sparc64")))]
    {
        rustix::fs::ioctl_ficlone(destination, source).map_err(Into::into)
    }
    #[cfg(any(target_arch = "sparc", target_arch = "sparc64"))]
    {
        // Linux does not provide FICLONE on SPARC. Use the copy fallback.
        let _ = (source, destination);
        Err(io::Error::from_raw_os_error(libc::EOPNOTSUPP))
    }
}

/// The previous output's file at `spare`, to write over, when a copy of
/// `len` bytes is worth it and nobody else can have that file.
pub fn claim_spare(spare: &Path, source: &File, len: u64) -> Option<File> {
    let wait = std::time::Duration::from_millis(if bald_input_cache_io::output_digest::forked() { 250 } else { 0 });
    (len >= bald_output_spare::LEAST).then(|| bald_output_spare::claim(spare, source, wait)).flatten()
}

/// Write `source`'s written bytes over a claimed spare.
pub fn fill_spare(source: &File, spare: &File, len: u64, unwritten: &[(u64, u64)]) -> io::Result<()> {
    let extents = retained_extents(source, len, unwritten, bald_output_policy::on_zfs(source));
    bald_output_spare::fill(source, spare, &extents, len)
}

pub fn copy_guarded(source: &File, destination: &File, len: u64, unwritten: &[(u64, u64)]) -> io::Result<()> {
    let buffered = bald_output_policy::on_zfs(source);
    if !buffered && clone_file(source, destination).is_ok() {
        return Ok(());
    }
    let extents = retained_extents(source, len, unwritten, buffered);
    if buffered {
        return bald_output_spare::fill(source, destination, &extents, len);
    }
    for &(start, end) in &extents {
        if let Err(error) = copy_extent(source, destination, start, end) {
            if matches!(error.raw_os_error(), Some(libc::EXDEV | libc::EOPNOTSUPP | libc::ENOSYS | libc::EINVAL)) {
                return bald_output_spare::fill(source, destination, &extents, len);
            }
            return Err(error);
        }
    }
    destination.set_len(len)
}

fn verify(
    par: &bald_par::Par,
    source: &File,
    destination: &File,
    before: &Metadata,
    expected: Option<CacheOutputIdentity>,
    links: bool,
    undisturbed: Option<Undisturbed>,
) -> io::Result<()> {
    let metadata = source.metadata()?;
    if verifies(par, before, &metadata, destination, expected, links, undisturbed) {
        Ok(())
    } else {
        Err(io::Error::other("output changed while retaining it"))
    }
}

/// Without an extent query, only skip pages the linker knows are zero.
/// Missing hints cost extra copying but cannot lose data.
fn retained_extents(source: &File, len: u64, unwritten: &[(u64, u64)], buffered: bool) -> Vec<(u64, u64)> {
    written(if buffered { vec![(0, len)] } else { data_extents(source, len) }, unwritten)
}

/// SEEK_DATA may conservatively report holes as data. Unsupported queries use
/// a dense copy; an ENXIO from SEEK_DATA means the rest is a hole.
fn data_extents(file: &File, len: u64) -> Vec<(u64, u64)> {
    use nix::errno::Errno;
    use nix::unistd::{Whence, lseek64};

    let mut extents = Vec::new();
    let mut at = 0;
    while at < len {
        let Ok(offset) = i64::try_from(at) else {
            return vec![(0, len)];
        };
        let start = match lseek64(file, offset, Whence::SeekData) {
            Ok(start) => start,
            Err(Errno::ENXIO) => break,
            Err(_) => return vec![(0, len)],
        };
        let Ok(end) = lseek64(file, start, Whence::SeekHole) else {
            return vec![(0, len)];
        };
        if end <= start {
            return vec![(0, len)];
        }
        extents.push(((start as u64).min(len), (end as u64).min(len)));
        at = end as u64;
    }
    extents
}

fn copy_extent(source: &File, destination: &File, start: u64, end: u64) -> io::Result<()> {
    use nix::errno::Errno;
    use nix::fcntl::copy_file_range;

    let mut input = i64::try_from(start).map_err(io::Error::other)?;
    let mut output = input;
    let mut remaining = end - start;
    while remaining != 0 {
        let count = remaining.min(1 << 30) as usize;
        match copy_file_range(source, Some(&mut input), destination, Some(&mut output), count) {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "retained output was truncated")),
            Ok(copied) => remaining -= copied as u64,
            Err(Errno::EINTR) => continue,
            Err(error) => return Err(error.into()),
        }
    }
    Ok(())
}

/// Metadata proves a source unchanged during the copy cheaply. It confirms
/// a seal only with [`Undisturbed`] evidence; otherwise, or if Cargo has
/// uplifted the output, the independent destination must match the seal's
/// pre-release digest.
pub fn verifies(
    par: &bald_par::Par,
    before: &Metadata,
    after: &Metadata,
    destination: &File,
    expected: Option<CacheOutputIdentity>,
    links: bool,
    undisturbed: Option<Undisturbed>,
) -> bool {
    let identity = |md: &Metadata| CacheOutputIdentity::of(md, metadata_identity(md));
    // A new hard link moves only the ctime.
    let same =
        if links { metadata_identity(before) == metadata_identity(after) } else { identity(before) == identity(after) };
    let sealed = |seal: CacheOutputIdentity| identity(before).with_digest(seal.digest()) == seal;
    if same && expected.is_none_or(|seal| undisturbed.is_some() && sealed(seal)) {
        return true;
    }
    expected.is_some_and(|seal| {
        metadata_identity(before) == seal.identity()
            && seal.digest().is_some_and(|digest| {
                bald_input_cache_io::output_digest::matches_file(par, destination, before.len(), digest)
            })
    })
}

#[cfg(test)]
mod tests {
    use super::{copy, copy_extent, retained_extents};
    use std::fs::File;
    use std::os::unix::fs::{FileExt as _, MetadataExt as _, PermissionsExt as _};
    use std::time::{Duration, UNIX_EPOCH};

    #[test]
    fn buffered_retention_skips_only_known_zero_pages_without_seeking() {
        use std::io::{Seek as _, SeekFrom};
        let mut source = tempfile::tempfile().unwrap();
        let len = 8 * 4096;
        source.set_len(len).unwrap();
        source.write_all_at(b"before", 4096).unwrap();
        source.write_all_at(b"after", 6 * 4096).unwrap();
        source.seek(SeekFrom::Start(17)).unwrap();
        let extents = retained_extents(&source, len, &[(4096 + 6, 6 * 4096)], true);
        assert_eq!(extents, [(0, 8192), (6 * 4096, len)]);
        assert_eq!(retained_extents(&source, len, &[], true), [(0, len)]);
        assert_eq!(source.stream_position().unwrap(), 17);
        let spare = tempfile::tempfile().unwrap();
        spare.write_all_at(&vec![1; len as usize], 0).unwrap();
        bald_output_spare::fill(&source, &spare, &extents, len).unwrap();
        let mut expected = vec![0; len as usize];
        let mut actual = vec![0; len as usize];
        source.read_exact_at(&mut expected, 0).unwrap();
        spare.read_exact_at(&mut actual, 0).unwrap();
        assert_eq!(actual, expected);
    }

    #[test]
    fn deferred_copy_without_a_digest_checks_the_published_generation() {
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("output");
        let kept = directory.path().join("kept");
        std::fs::write(&output, b"original").unwrap();
        let md = std::fs::metadata(&output).unwrap();
        let seal = bald_cache_output_identity::CacheOutputIdentity::of(&md, bald_input_name::metadata_identity(&md));
        bald_test_support_par::par(|par| copy(par, &output, &kept, Some(seal), &[], false, None)).unwrap();
        std::thread::sleep(Duration::from_millis(20));
        std::fs::write(&output, b"modified").unwrap();
        File::options().write(true).open(&output).unwrap().set_modified(md.modified().unwrap()).unwrap();
        assert!(bald_test_support_par::par(|par| copy(par, &output, &kept, Some(seal), &[], false, None)).is_err());
        assert_eq!(std::fs::read(&kept).unwrap(), b"original");
    }

    #[test]
    fn sparse_snapshots_keep_bytes_mode_time_and_independent_storage() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("output");
        let destination = directory.path().join("kept");
        let file = File::create(&source).unwrap();
        let len = 24 << 20;
        file.set_len(len).unwrap();
        for offset in [123, (8 << 20) - 3, 12 << 20, (20 << 20) + 5] {
            file.write_all_at(b"nonzero bytes crossing page boundaries", offset).unwrap();
        }
        file.set_permissions(std::fs::Permissions::from_mode(0o751)).unwrap();
        let modified = UNIX_EPOCH + Duration::new(1_700_000_000, 123_456_789);
        file.set_modified(modified).unwrap();
        let peer = directory.path().join("cargo-peer");
        std::fs::hard_link(&source, &peer).unwrap();
        bald_test_support_par::par(|par| copy(par, &source, &destination, None, &[], false, None)).unwrap();
        let kept = std::fs::metadata(&destination).unwrap();
        assert_eq!(std::fs::read(&source).unwrap(), std::fs::read(&destination).unwrap());
        assert_eq!(kept.len(), len);
        assert_eq!(kept.permissions().mode() & 0o777, 0o751);
        assert_eq!(kept.modified().unwrap(), modified);
        assert_ne!(kept.ino(), file.metadata().unwrap().ino());
        let read = File::open(&source).unwrap();
        if retained_extents(&read, len, &[], bald_output_policy::on_zfs(&read)).as_slice() != [(0, len)] {
            assert!(kept.blocks() * 512 < len / 2);
        }
        // Writing either generation cannot write through Cargo's hard link.
        file.write_all_at(b"next", 123).unwrap();
        let mut bytes = [0; 4];
        File::open(&destination).unwrap().read_exact_at(&mut bytes, 123).unwrap();
        assert_eq!(&bytes, b"nonz");
        assert_eq!(std::fs::read(&source).unwrap(), std::fs::read(&peer).unwrap());
    }

    #[test]
    fn unwritten_ranges_become_holes_and_read_as_the_source_does() {
        use super::written;
        assert_eq!(written(vec![(0, 100_000)], &[(5000, 20_000), (90_000, 200_000)]), [(0, 8192), (16384, 90112)]);
        assert_eq!(written(vec![(0, 4096), (8192, 12288)], &[(0, 16384)]), []);
        assert_eq!(written(vec![(100, 200)], &[(300, 9000), (1, 5000)]), [(100, 200)]);
        let directory = tempfile::tempdir().unwrap();
        let (source, destination) = (directory.path().join("output"), directory.path().join("kept"));
        let len = 32u64 << 20;
        let mut bytes = vec![7u8; len as usize];
        let room = (3u64 << 20) + 17..(29u64 << 20) + 5;
        bytes[room.start as usize..room.end as usize].fill(0);
        std::fs::write(&source, &bytes).unwrap();
        bald_test_support_par::par(|par| {
            copy(par, &source, &destination, None, &[(room.start, room.end)], false, None)
        })
        .unwrap();
        assert!(std::fs::read(&destination).unwrap() == bytes);
        // A clone shares every block, so its count says nothing of holes.
        let clones = super::reflink(&File::open(&source).unwrap(), &File::create(directory.path().join("p")).unwrap());
        assert!(clones.is_ok() || std::fs::metadata(&destination).unwrap().blocks() * 512 < len / 2);
    }

    #[test]
    fn an_all_hole_output_retains_its_logical_length() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("holes");
        let destination = directory.path().join("kept");
        File::create(&source).unwrap().set_len(20 << 20).unwrap();
        bald_test_support_par::par(|par| copy(par, &source, &destination, None, &[], false, None)).unwrap();
        assert_eq!(std::fs::read(&source).unwrap(), std::fs::read(&destination).unwrap());
    }

    #[test]
    fn copying_one_extent_preserves_both_cursors_and_the_surrounding_bytes() {
        use std::io::{Seek as _, SeekFrom};
        let mut source = tempfile::tempfile().unwrap();
        let mut destination = tempfile::tempfile().unwrap();
        source.write_all_at(b"abcdefgh", 0).unwrap();
        destination.write_all_at(b"01234567", 0).unwrap();
        source.seek(SeekFrom::Start(1)).unwrap();
        destination.seek(SeekFrom::Start(7)).unwrap();
        copy_extent(&source, &destination, 2, 5).unwrap();
        assert_eq!(source.stream_position().unwrap(), 1);
        assert_eq!(destination.stream_position().unwrap(), 7);
        let mut bytes = [0; 8];
        destination.read_exact_at(&mut bytes, 0).unwrap();
        assert_eq!(&bytes, b"01cde567");
    }

    #[test]
    fn truncated_sources_fail_without_reading_a_mapping() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("short");
        std::fs::write(&source, b"short").unwrap();
        let destination = File::create(directory.path().join("kept")).unwrap();
        let error = copy_extent(&File::open(source).unwrap(), &destination, 0, 8192).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn sparse_extents_above_four_gib_keep_their_offsets() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("wide");
        let destination = directory.path().join("kept");
        let offset = (1u64 << 32) + 123;
        let file = File::create(&source).unwrap();
        file.set_len(offset + 8192).unwrap();
        file.write_all_at(b"high offset", offset).unwrap();
        let file = File::open(&source).unwrap();
        // A filesystem may report holes conservatively. Do not turn this
        // offset test into a multi-gigabyte dense write on such a backend.
        let extents = retained_extents(&file, file.metadata().unwrap().len(), &[], bald_output_policy::on_zfs(&file));
        if extents.iter().map(|&(start, end)| end - start).sum::<u64>() > 64 << 20 {
            return;
        }
        bald_test_support_par::par(|par| copy(par, &source, &destination, None, &[], false, None)).unwrap();
        let kept = File::open(destination).unwrap();
        assert_eq!(kept.metadata().unwrap().len(), offset + 8192);
        let mut bytes = [0; 11];
        kept.read_exact_at(&mut bytes, offset).unwrap();
        assert_eq!(&bytes, b"high offset");
        kept.read_exact_at(&mut bytes, offset - 11).unwrap();
        assert_eq!(bytes, [0; 11]);
    }
}
