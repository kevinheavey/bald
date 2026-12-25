use bald_input_generation_note::{file_note_racy, path_note};
#[cfg(windows)]
use bald_input_name::file_identity;
use bald_input_name::{MetadataIdentity, NoteTime, metadata_identity};
use bald_output_stat::OutputStat;

pub mod namespace;
pub mod output_digest;
pub mod spare_note;

/// Whether the file's mtime can still move when its dirty pages are written
/// back. Local Linux filesystems stamp mtime at the write fault, so a
/// finished output's mtime is already final, and so it is on a local NTFS or
/// ReFS volume once the output is closed; network and FUSE filesystems let
/// the server stamp it when the data arrives. Unknown platforms are assumed
/// to behave like the latter.
pub fn mtime_moves_at_writeback(file: &std::fs::File) -> bool {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        statfs_moves(nix::sys::statfs::fstatfs(file))
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        !bald_output_windows_map::on_local_volume(file)
    }
}

/// [`mtime_moves_at_writeback`] for the file at `path`, without opening it:
/// an open is a round trip to a FUSE server, which drops the file's page
/// cache there.
pub fn mtime_moves_at_writeback_at(path: &std::path::Path) -> bool {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        statfs_moves(nix::sys::statfs::statfs(path))
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        !bald_output_windows_map::local_volume(path)
    }
}

/// Assume timestamps can move if the filesystem cannot be identified.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn statfs_moves(stat: nix::Result<nix::sys::statfs::Statfs>) -> bool {
    let Ok(stat) = stat else {
        return true;
    };
    #[cfg(target_os = "linux")]
    {
        const REMOTE: [u32; 10] = [
            0x6969,      // NFS
            0xFF53_4D42, // CIFS
            0xFE53_4D42, // SMB2
            0x517B,      // SMB
            0x6573_5546, // FUSE
            0x0102_1997, // 9P
            0x00C3_6400, // Ceph
            0x5346_414F, // AFS
            0x0BD0_0BD0, // Lustre
            0x4750_4653, // GPFS
        ];
        // Every magic fits in 32 bits; `f_type`'s width varies by target.
        REMOTE.contains(&(stat.filesystem_type().0 as u32))
    }
    #[cfg(target_os = "macos")]
    {
        // APFS and HFS+ set a file's mtime when it is written, so only a
        // network or user-space filesystem can move it later.
        !matches!(stat.filesystem_type_name(), "apfs" | "hfs")
    }
}

/// The file a relink cache keeps beside itself at `cache`, named by
/// `suffix`: the cache's path with `suffix` appended.
pub fn side_file(cache: &std::path::Path, suffix: &str) -> std::path::PathBuf {
    let mut path = cache.as_os_str().to_owned();
    path.push(suffix);
    path.into()
}

/// Publish a cache side record with its sibling temporary file. A failed
/// write or rename invalidates the previous record.
#[inline]
pub fn write_side_record(path: &std::path::Path, record: Vec<u8>) {
    let temporary = side_file(path, ".tmp");
    if std::fs::write(&temporary, record).is_err() || std::fs::rename(&temporary, path).is_err() {
        let _ = std::fs::remove_file(path);
    }
}

pub fn stat_id(md: &std::fs::Metadata) -> MetadataIdentity {
    metadata_identity(md)
}

/// Whether `metadata` and `identity` describe the output `loaded` recorded.
/// Inode and device are part of the identity, so a recreated output with a
/// copied timestamp does not match. The ctime (Windows' handle ChangeTime)
/// catches an in-place edit that put the mtime back (`touch -r`, a tool
/// preserving timestamps). A `restored` output, the cache's validated
/// image copied to a fresh inode, matches on size and mtime alone.
/// `cache`, if known, lets a ctime moved only by naming the output's spare
/// (`spare_note`) through.
pub fn is_loaded_output(
    loaded: &bald_input_cache_format::Loaded<'_>,
    output: &OutputStat,
    restored: bool,
    cache: Option<&std::path::Path>,
) -> bool {
    let identity = output.identity;
    let recorded = [loaded.out_ino, loaded.out_dev, loaded.out_size, loaded.out_mtime_ns, loaded.out_ctime_ns];
    let same_file = restored
        || ((identity.inode, identity.device) == (loaded.out_ino, loaded.out_dev)
            && (output.change_ns == loaded.out_ctime_ns
                || cache.is_some_and(|cache| spare_note::moved_by_spare(cache, recorded, output))));
    same_file && (identity.size, identity.mtime_ns) == (loaded.out_size, loaded.out_mtime_ns)
}

pub fn stat_file(file: &std::fs::File) -> Option<MetadataIdentity> {
    stat_file_timed(file).map(|(identity, _)| identity)
}

/// Open a loaded cache for in-place updates, but only while `path` still
/// names the file that was loaded (`loaded`'s device and inode). A cache
/// renamed over it since, by another link of this output or one sharing the
/// cache, has its fields elsewhere: writing the old offsets would corrupt it.
/// The check is on the opened descriptor, so a later rename cannot redirect
/// the writes.
pub fn open_loaded_cache(path: &std::path::Path, loaded: MetadataIdentity) -> Option<std::fs::File> {
    let file = std::fs::OpenOptions::new().read(true).write(true).open(path).ok()?;
    let now = stat_file(&file)?;
    (now.device == loaded.device && now.inode == loaded.inode).then_some(file)
}

/// `stat_file`, with the timestamps a relink cache records from the same stat.
/// A racy stat (see `changed_recently`) records a zero stamp, as a full
/// link's notes do: a same-size rewrite in the same timestamp tick would
/// leave the times as read, and the next link must prove the content.
fn stat_file_timed(file: &std::fs::File) -> Option<(MetadataIdentity, NoteTime)> {
    let (metadata, identity) = stat_file_with_metadata(file)?;
    let (time, racy) = file_note_racy(file, &metadata);
    let stamp = if racy { 0 } else { time.stamp };
    Some((identity, NoteTime { stamp, ..time }))
}

/// Strong handle identity and its original metadata from one stat. Callers
/// can retain unsanitized times without adding a second filesystem query.
pub fn stat_file_with_metadata(file: &std::fs::File) -> Option<(std::fs::Metadata, MetadataIdentity)> {
    let metadata = file.metadata().ok()?;
    #[cfg(unix)]
    let identity = stat_id(&metadata);
    #[cfg(windows)]
    let identity = file_identity(file, &metadata)?;
    Some((metadata, identity))
}

pub fn stat_path(path: &std::path::Path) -> Option<(std::fs::Metadata, MetadataIdentity)> {
    #[cfg(unix)]
    {
        let metadata = std::fs::metadata(path).ok()?;
        let identity = stat_id(&metadata);
        Some((metadata, identity))
    }
    #[cfg(windows)]
    {
        let file = std::fs::File::open(path).ok()?;
        let metadata = file.metadata().ok()?;
        let identity = file_identity(&file, &metadata)?;
        Some((metadata, identity))
    }
}

/// Open a file kept beside the relink cache for reading (and writing, if
/// `write`), if it is a regular file. Opening or reading a FIFO there would
/// wait for a writer that never comes, so the open does not wait and
/// anything but a file is refused.
pub fn open_regular<const WRITE: bool>(path: &std::path::Path) -> std::io::Result<std::fs::File> {
    let write = WRITE;
    let mut options = std::fs::OpenOptions::new();
    options.read(true).write(write);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, libc::O_NONBLOCK);
    let file = options.open(path)?;
    if file.metadata()?.is_file() { Ok(file) } else { Err(std::io::Error::other("not a regular file")) }
}

pub fn read_regular(path: &std::path::Path) -> std::io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut open_regular::<false>(path)?, &mut bytes)?;
    Ok(bytes)
}

/// Replace what the file at `path` holds, as `std::fs::write` does, but
/// without waiting for a FIFO's reader.
pub fn write_regular(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create(true).truncate(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, libc::O_NONBLOCK);
    std::io::Write::write_all(&mut options.open(path)?, bytes)
}

#[inline]
pub fn write_at(file: &std::fs::File, bytes: &[u8], offset: u64) -> std::io::Result<usize> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        file.write_at(bytes, offset)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt;
        file.seek_write(bytes, offset)
    }
}

pub fn read_exact_at(file: &std::fs::File, mut bytes: &mut [u8], mut offset: u64) -> std::io::Result<()> {
    while !bytes.is_empty() {
        #[cfg(unix)]
        let read = std::os::unix::fs::FileExt::read_at(file, bytes, offset);
        #[cfg(windows)]
        let read = std::os::windows::fs::FileExt::seek_read(file, bytes, offset);
        match read {
            Ok(0) => return Err(std::io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => {
                bytes = &mut bytes[n..];
                offset += n as u64;
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

pub fn write_all_at(file: &std::fs::File, mut bytes: &[u8], mut offset: u64) -> std::io::Result<()> {
    while !bytes.is_empty() {
        match write_at(file, bytes, offset) {
            Ok(0) => return Err(std::io::ErrorKind::WriteZero.into()),
            Ok(n) => {
                bytes = &bytes[n..];
                offset += n as u64;
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

/// When the latest link of this process began, in nanoseconds of the wall
/// clock and of the clock of file times; zero before any did.
#[cfg(target_os = "linux")]
static LINK_BEGAN: [std::sync::atomic::AtomicU64; 2] = [const { std::sync::atomic::AtomicU64::new(0) }; 2];

/// Note that a link begins: every input its command names was written by now.
pub fn link_begins() {
    #[cfg(target_os = "linux")]
    for (began, clock) in LINK_BEGAN.iter().zip([rustix::time::ClockId::Realtime, FILE_CLOCK]) {
        began.store(clock_now(clock), std::sync::atomic::Ordering::Relaxed);
    }
}

/// The clock Linux stamps files with. It moves once a tick (1 to 10 ms), and
/// is up to two ticks behind the wall clock. Since 6.13 the kernel gives a
/// file whose times were read since its last write the wall clock's time.
#[cfg(target_os = "linux")]
const FILE_CLOCK: rustix::time::ClockId = rustix::time::ClockId::RealtimeCoarse;

#[cfg(target_os = "linux")]
fn clock_now(clock: rustix::time::ClockId) -> u64 {
    let now = rustix::time::clock_gettime(clock);
    let seconds = u64::try_from(now.tv_sec).unwrap_or_default();
    seconds.saturating_mul(1_000_000_000).saturating_add(now.tv_nsec as u64)
}

/// Give a finished output its modification time.
///
/// The time must not be one the kernel gives a later write: an immediate
/// same-length write would then pass the cached output proof. It must also
/// not be ahead of the clock files are stamped with: a build's next step
/// would make files older than this input of theirs, and run again. On
/// Linux it is just before the current tick, if the link began before that,
/// which keeps it after the inputs' times. A shorter link takes the kernel's
/// time where that tells writes within a tick apart. Before Linux 6.13 it
/// takes the wall clock's, unless its inputs' times are of an earlier tick.
#[cfg(unix)]
pub fn touch_modified(path: &std::path::Path) -> std::io::Result<()> {
    if path.as_os_str().as_encoded_bytes().contains(&0) {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "output path contains an interior NUL"));
    }
    #[cfg(target_os = "linux")]
    {
        let tick = clock_now(FILE_CLOCK);
        let [began, began_tick] = LINK_BEGAN.each_ref().map(|began| began.load(std::sync::atomic::Ordering::Relaxed));
        if began != 0 && began < tick {
            return set_modified(path, tick - 1);
        }
        std::fs::metadata(path)?;
        set_time(path, &nix::sys::time::TimeSpec::UTIME_NOW)?;
        let given = bald_input_name::change_time_ns(&std::fs::metadata(path)?);
        if given > tick && given != clock_now(FILE_CLOCK) {
            return Ok(());
        }
        if began_tick != 0 && began_tick < tick {
            return set_modified(path, tick - 1);
        }
    }
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(std::io::Error::other)?;
    set_modified(path, now.as_nanos().try_into().map_err(std::io::Error::other)?)
}

#[cfg(unix)]
fn set_modified(path: &std::path::Path, nanoseconds: u64) -> std::io::Result<()> {
    use nix::sys::time::{TimeSpec, TimeValLike as _};
    set_time(path, &TimeSpec::nanoseconds(nanoseconds.try_into().map_err(std::io::Error::other)?))
}

#[cfg(unix)]
fn set_time(path: &std::path::Path, modified: &nix::sys::time::TimeSpec) -> std::io::Result<()> {
    use nix::fcntl::AT_FDCWD;
    use nix::sys::stat::{UtimensatFlags, utimensat};
    utimensat(AT_FDCWD, path, &nix::sys::time::TimeSpec::UTIME_OMIT, modified, UtimensatFlags::FollowSymlink)
        .map_err(std::io::Error::from)
}

/// Opened for its attributes alone: Windows refuses to open a program that is
/// running for writing, but lets its times be set.
#[cfg(windows)]
pub fn touch_modified(path: &std::path::Path) -> std::io::Result<()> {
    use std::os::windows::fs::OpenOptionsExt as _;
    let write_attributes = windows_sys::Win32::Storage::FileSystem::FILE_WRITE_ATTRIBUTES;
    let file = std::fs::OpenOptions::new().access_mode(write_attributes).open(path)?;
    let times = std::fs::FileTimes::new().set_modified(std::time::SystemTime::now());
    file.set_times(times)
}

/// Give a finished output still at its working name (an owned
/// `transaction.resolve(output)`) its final mtime, and read the identity it
/// keeps when it is published: what is there later under another one, another
/// program wrote. `None` for an output written in place, and where the mtime
/// moves at writeback.
pub fn settle_staged(working: std::borrow::Cow<'_, std::path::Path>) -> Option<MetadataIdentity> {
    let std::borrow::Cow::Owned(working) = working else { return None };
    let final_mtime =
        cfg!(target_os = "linux") && !mtime_moves_at_writeback_at(&working) && touch_modified(&working).is_ok();
    if !final_mtime {
        return None;
    }
    stat_path(&working).map(|(_, identity)| identity)
}

/// Read one large-batch patch candidate while proving that the opened file did
/// not change under us. The verified times can then be committed directly;
/// re-statting every patched path after the parallel proof would serialize the
/// batch again and could accidentally record a replacement we never read.
#[inline(never)]
pub fn read_stable_patch_candidate(
    path: &str,
    before: MetadataIdentity,
    max_bytes: u64,
) -> Option<(Vec<u8>, NoteTime)> {
    use std::io::Read;
    let mut file = std::fs::File::open(path).ok()?;
    if before.size > max_bytes {
        return None;
    }
    let expected = usize::try_from(before.size).ok()?;
    let data = read_candidate_bytes(&mut file, expected)?;
    let mut extra = [0u8; 1];
    if file.read(&mut extra).ok()? != 0 {
        return None;
    }
    let (after, time) = stat_file_timed(&file)?;
    if before != after {
        return None;
    }
    Some((data, time))
}

/// [`read_stable_patch_candidate`] for a caller that keeps none of the
/// bytes: each piece read into `piece` is given to `each` in order.
pub fn scan_stable_patch_candidate(
    path: &str,
    before: MetadataIdentity,
    piece: &mut [u8],
    mut each: impl FnMut(&[u8]),
) -> Option<NoteTime> {
    use std::io::Read;
    let mut file = std::fs::File::open(path).ok()?;
    let mut left = before.size;
    loop {
        match file.read(piece) {
            // The file ends where it was said to, and not before.
            Ok(0) if left == 0 => break,
            Ok(count) if count as u64 <= left && count != 0 => {
                each(&piece[..count]);
                left -= count as u64;
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
            _ => return None,
        }
    }
    let (after, time) = stat_file_timed(&file)?;
    (before == after).then_some(time)
}

#[cfg(unix)]
mod read_candidate;
#[cfg(unix)]
use read_candidate::read_candidate_bytes;

#[cfg(not(unix))]
fn read_candidate_bytes(file: &mut std::fs::File, expected: usize) -> Option<Vec<u8>> {
    use std::io::Read;
    let mut data = Vec::with_capacity(expected);
    file.take(expected as u64).read_to_end(&mut data).ok()?;
    (data.len() == expected).then_some(data)
}

/// Open a patch candidate too large to read (the caller maps it), proving
/// it is the file `before` describes, with the times to record for it:
/// as `read_stable_patch_candidate`'s, a racy stat's carry no stamp.
pub fn open_stable_patch_candidate(path: &str, before: MetadataIdentity) -> Option<(std::fs::File, NoteTime)> {
    let file = std::fs::File::open(path).ok()?;
    let (after, time) = stat_file_timed(&file)?;
    (before == after).then_some((file, time))
}

/// Whether an input is gone since the link read it. What the link mapped or
/// read still holds the bytes it linked: deleting a file does not change
/// them, and rustc deletes its objects as soon as the link returns, often
/// before the lingering child has recorded them.
pub fn vanished(path: impl AsRef<std::path::Path>) -> bool {
    std::fs::metadata(path).is_err_and(|error| error.kind() == std::io::ErrorKind::NotFound)
}

/// Read a size-checked identity for the bytes an input cache consumed.
pub fn time_now(path: impl AsRef<std::path::Path>, size: u64) -> Option<NoteTime> {
    let metadata = std::fs::metadata(path.as_ref()).ok()?;
    (metadata.len() == size).then(|| path_note(path.as_ref(), &metadata))
}

#[cfg(test)]
mod stable_read_tests {
    #[test]
    #[cfg(unix)]
    fn known_size_buffer_handles_partial_reads_and_early_eof() {
        use std::io::Write;
        use std::os::fd::OwnedFd;
        use std::os::unix::net::UnixStream;
        for expected in [8, 9] {
            let (reader, mut writer) = UnixStream::pair().unwrap();
            let worker = std::thread::spawn(move || {
                for bytes in [&b"ab"[..], &b"cde"[..], &b"fgh"[..]] {
                    writer.write_all(bytes).unwrap();
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
            });
            let mut file = std::fs::File::from(OwnedFd::from(reader));
            let data = super::read_candidate_bytes(&mut file, expected);
            if expected == 8 {
                assert_eq!(data.as_deref(), Some(&b"abcdefgh"[..]));
            } else {
                assert!(data.is_none());
            }
            worker.join().unwrap();
        }
    }

    #[test]
    fn known_size_buffer_leaves_the_trailing_byte_for_the_growth_check() {
        use std::io::{Read, Seek, Write};
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(b"abcd").unwrap();
        for expected in [0, 3] {
            file.rewind().unwrap();
            assert_eq!(super::read_candidate_bytes(&mut file, expected).unwrap(), &b"abcd"[..expected]);
            let mut extra = [0];
            file.read_exact(&mut extra).unwrap();
            assert_eq!(extra[0], b"abcd"[expected]);
        }
    }

    /// A patch link records the times its candidate was read under. Read
    /// within a timestamp tick of a write, they would also describe a
    /// same-size rewrite later in that tick, which a later link would then
    /// take for unchanged: such a read must record a stamp that never
    /// matches.
    #[test]
    fn a_racy_patch_candidate_read_records_no_stamp() {
        let path = std::env::temp_dir().join(format!(
            "bald-racy-patch-read-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::write(&path, b"new").unwrap();
        let file = std::fs::File::open(&path).unwrap();
        let (_, racy) = super::stat_file_timed(&file).unwrap();
        // A write generation (macOS) moves at every write: nothing is racy there.
        assert!(racy.stamp == 0 || cfg!(target_os = "macos"), "a just-written file is racy");
        std::thread::sleep(std::time::Duration::from_millis(60));
        let (_, settled) = super::stat_file_timed(&file).unwrap();
        assert_eq!(settled, bald_input_generation_note::file_note(&file, &file.metadata().unwrap()));
        assert_eq!(settled.mtime_ns, racy.mtime_ns);
        let _ = std::fs::remove_file(path);
    }
}
