//! Prepared copy-on-write files, owned until an output transaction adopts them.
pub mod cleanup;
#[cfg(target_os = "macos")]
mod dense;

use std::fs::File;
use std::io;
use std::path::Path;
#[cfg(any(test, target_os = "macos"))]
use std::path::PathBuf;

#[cfg(any(test, target_os = "macos"))]
pub struct Ready {
    file: Option<File>,
    path: PathBuf,
    _staging: Option<bald_output_stage::staging::Staging>,
}

#[cfg(any(test, target_os = "macos"))]
impl Ready {
    pub fn file(&self) -> &File {
        self.file.as_ref().expect("unconsumed clone")
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// The caller now owns publication and cleanup of this file.
    pub fn into_file(mut self) -> File {
        self.file.take().expect("unconsumed clone")
    }
}

#[cfg(any(test, target_os = "macos"))]
impl Drop for Ready {
    fn drop(&mut self) {
        if let Some(file) = &self.file {
            let ours = file.metadata().ok().and_then(|md| bald_output_stage::file_identity(file, &md));
            if ours.is_some() && ours == bald_output_stage::entry_identity(&self.path).ok() {
                let _ = std::fs::remove_file(&self.path);
            }
            bald_output_stage::cleanup::forget(&self.path);
        }
    }
}

#[cfg(target_os = "macos")]
fn clone_to(source: &File, path: &Path) -> io::Result<bool> {
    use nix::NixPath as _;
    use rustix::fs::{CWD, CloneFlags, fclonefileat};
    // Reject invalid paths, but allow a copy fallback if cloning fails.
    path.with_nix_path(|name| fclonefileat(source, CWD, name, CloneFlags::empty()).is_ok()).map_err(Into::into)
}

/// Prepare a fresh inode. Small executables copy sequentially: scattered APFS
/// COW faults cost more than copying their bytes. Larger files and side artifacts
/// share their blocks where supported; unsupported filesystems return None.
#[cfg(target_os = "macos")]
pub fn copy<const EXECUTABLE: bool>(source: &File, path: &Path) -> io::Result<Option<Ready>> {
    use std::os::unix::fs::PermissionsExt as _;
    let change = bald_output_stage::cleanup::WorkingFileGuard::new()?;
    // Bounded to 2 MiB: larger images must keep work proportional to
    // changed pages, rather than copying the entire executable.
    let len = source.metadata()?.len();
    if EXECUTABLE && len <= 2 << 20 {
        use std::io::Write as _;
        use std::os::unix::fs::{FileExt as _, OpenOptionsExt as _};
        let file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(bald_output_stage::output_mode(EXECUTABLE))
            .open(path)?;
        bald_output_stage::cleanup::remember(path);
        let ready = Ready { file: Some(file), path: path.to_owned(), _staging: None };
        let mut bytes = vec![0; len as usize];
        source.read_exact_at(&mut bytes, 0)?;
        ready.file().write_all(&bytes)?;
        drop(change);
        return Ok(Some(ready));
    }
    if !clone_to(source, path)? {
        return Ok(None);
    }
    let opened = File::options().read(true).write(true).open(path);
    let file = match opened {
        Ok(file) => file,
        Err(error) => {
            let _ = std::fs::remove_file(path);
            return Err(error);
        }
    };
    bald_output_stage::cleanup::remember(path);
    drop(change);
    let ready = Ready { file: Some(file), path: path.to_owned(), _staging: None };
    let mode = bald_output_stage::output_mode(EXECUTABLE);
    if ready.file().metadata()?.permissions().mode() & 0o7777 != mode {
        ready.file().set_permissions(std::fs::Permissions::from_mode(mode))?;
    }
    if EXECUTABLE {
        unshare(ready.file(), len)?;
    }
    Ok(Some(ready))
}

/// Rewrite a fresh clone's first page with its own bytes. APFS charges a
/// clone's first change for the whole file (copying its extent records,
/// it appears), more the longer ago its source was written: for typst's
/// 124 MB image, 3 ms right after the write and 60-90 ms once it had sat
/// 15 s or more. A patch rewrites the header page anyway, and the clone is
/// prepared while the patch plans, so the wait overlaps that work instead
/// of stalling the patch's first write.
#[cfg(target_os = "macos")]
fn unshare(file: &File, len: u64) -> io::Result<()> {
    use std::os::unix::fs::FileExt as _;
    let mut page = vec![0; len.min(16 << 10) as usize];
    file.read_exact_at(&mut page, 0)?;
    file.write_all_at(&page, 0)
}

#[cfg(any(test, target_os = "macos"))]
fn fresh_executable(path: &Path) -> io::Result<Ready> {
    let change = bald_output_stage::cleanup::WorkingFileGuard::new()?;
    let mut options = File::options();
    options.read(true).write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        options.mode(bald_output_stage::output_mode(true));
    }
    let file = options.open(path)?;
    bald_output_stage::cleanup::remember(path);
    let ready = Ready { file: Some(file), path: path.to_owned(), _staging: None };
    drop(change);
    Ok(ready)
}

#[cfg(target_os = "macos")]
type Cloned = io::Result<Option<Ready>>;
#[cfg(target_os = "macos")]
type CloneJob = Box<dyn FnOnce() -> Cloned + Send>;
#[cfg(target_os = "macos")]
type ClaimSlot = std::sync::Arc<bald_par::Mutex<Option<CloneJob>>>;

/// Only macOS prepares clones in the background.
#[cfg(not(target_os = "macos"))]
pub enum Pending {}

/// An executable inode being prepared on the pool. Whoever claims the job
/// first runs it: a worker, or the waiter when no worker has started it (a
/// one-worker pool, or several concurrent library links, must not wait on a
/// queued clone). So a waiter never runs other queued jobs, and finishing or
/// dropping needs no `Par`.
#[cfg(target_os = "macos")]
pub struct Pending(Option<(ClaimSlot, std::sync::mpsc::Receiver<Cloned>)>);

#[cfg(target_os = "macos")]
impl Pending {
    /// Prepare an executable inode in the background.
    pub fn start(
        par: &bald_par::Par,
        source: Option<&File>,
        path: PathBuf,
        staging: bald_output_stage::staging::Staging,
    ) -> io::Result<Self> {
        let source = source.map(File::try_clone).transpose()?;
        let (send, receive) = std::sync::mpsc::sync_channel(1);
        let job: CloneJob = Box::new(move || {
            match source {
                Some(source) => copy::<true>(&source, &path),
                None => fresh_executable(&path).map(Some),
            }
            .map(|ready| {
                ready.map(|mut ready| {
                    // Keep the working name claimed until this copy is adopted or
                    // deleted, even when the original transaction drops first.
                    ready._staging = Some(staging);
                    ready
                })
            })
        });
        let slot = std::sync::Arc::new(bald_par::Mutex::new(Some(job)));
        let claim = std::sync::Arc::clone(&slot);
        par.spawn(move |_| {
            if let Some(job) = claim.with(Option::take) {
                let _ = send.send(job());
            }
        });
        Ok(Self(Some((slot, receive))))
    }

    pub fn finish(mut self) -> Cloned {
        let (slot, receive) = self.0.take().expect("unconsumed clone job");
        wait(&slot, receive)
    }
}

#[cfg(target_os = "macos")]
impl Drop for Pending {
    fn drop(&mut self) {
        if let Some((slot, receive)) = self.0.take() {
            // A declined proof still waits for and removes its private clone.
            let _ = wait(&slot, receive);
        }
    }
}

#[cfg(target_os = "macos")]
fn wait(slot: &bald_par::Mutex<Option<CloneJob>>, receive: std::sync::mpsc::Receiver<Cloned>) -> Cloned {
    if let Some(job) = slot.with(Option::take) {
        return job();
    }
    // A worker is running it: it needs nothing from this thread.
    receive.recv().unwrap_or_else(|_| Err(io::Error::other("output clone worker stopped")))
}

/// Apply one complete patch to an unmodified private copy of `source`, on
/// a never-executed inode. Compare through
/// the page cache before writing: a large signature mostly repeats the old
/// page hashes, and APFS must not COW those unchanged blocks.
#[cfg(target_os = "macos")]
pub fn write(file: &File, source: &File, writes: &[(u64, &[u8])], len: u64) -> io::Result<()> {
    use std::os::unix::fs::FileExt as _;
    let size = usize::try_from(source.metadata()?.len()).map_err(io::Error::other)?;
    for &(at, bytes) in writes {
        if at.checked_add(bytes.len() as u64).is_none_or(|end| end > len) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "signed patch write exceeds the image"));
        }
    }
    if file.metadata()?.len() != len {
        file.set_len(len)?;
    }
    // Split references and order each page's fragments by original write
    // order, preserving last-write-wins with only two page-sized buffers.
    let page = bald_memory_advice::pages::page_size().max(4096) as u64;
    let mut pieces = Vec::new();
    for (order, &(mut at, mut bytes)) in writes.iter().enumerate() {
        while !bytes.is_empty() {
            let base = at / page * page;
            let count = bytes.len().min((page - (at - base)) as usize);
            pieces.push((base, order, (at - base) as usize, &bytes[..count]));
            at += count as u64;
            bytes = &bytes[count..];
        }
    }
    pieces.sort_unstable_by_key(|&(base, order, _, _)| (base, order));
    let mut original = Vec::new();
    let mut patched = Vec::new();
    let mut cursor = 0;
    while cursor < pieces.len() {
        // Adjacent dirty pages share one bounded read and write buffer. Keep
        // the comparison at VM-page granularity so identical APFS blocks
        // remain shared, including unchanged pages inside a dense patch.
        let base = pieces[cursor].0;
        let mut end = (base + page).min(len);
        let mut stop = cursor + 1;
        while stop < pieces.len() {
            let next = pieces[stop].0;
            let next_end = (next + page).min(len);
            if next > end || next_end - base > 1 << 20 {
                break;
            }
            end = end.max(next_end);
            stop += 1;
        }
        original.resize((end - base) as usize, 0);
        original.fill(0);
        let present = (size as u64).saturating_sub(base).min(end - base) as usize;
        source.read_exact_at(&mut original[..present], base)?;
        patched.clone_from(&original);
        for &(at, _, within, bytes) in &pieces[cursor..stop] {
            let start = (at - base) as usize + within;
            patched[start..start + bytes.len()].copy_from_slice(bytes);
        }
        let mut run = None;
        for (index, (before, after)) in original.chunks(page as usize).zip(patched.chunks(page as usize)).enumerate() {
            let at = index * page as usize;
            if before != after {
                run.get_or_insert(at);
            } else if let Some(start) = run.take() {
                file.write_all_at(&patched[start..at], base + start as u64)?;
            }
        }
        if let Some(start) = run {
            file.write_all_at(&patched[start..], base + start as u64)?;
        }
        cursor = stop;
    }
    Ok(())
}

/// Read a published patch of at most 64 MiB into the page cache, after
/// the link. A patch publishes a fresh clone, whose pages nothing has read:
/// the next patch would otherwise read what it leaves alone of the old
/// image from disk. Larger images are left to their reads, which a byte
/// patch keeps few. A hint, which may fail unseen.
pub fn warm(path: &std::path::Path) {
    #[cfg(target_os = "macos")]
    if let Ok(file) = File::open(path)
        && let Ok(metadata) = file.metadata()
        && metadata.len() <= 64 << 20
    {
        let len = metadata.len();
        let advice = libc::radvisory { ra_offset: 0, ra_count: len as libc::c_int };
        let _ = nix::fcntl::fcntl(&file, nix::fcntl::FcntlArg::F_RDADVISE(advice));
    }
    #[cfg(not(target_os = "macos"))]
    let _ = path;
}

/// Write changed image pages followed by their complete signature.
#[cfg(target_os = "macos")]
pub fn write_pages<'a>(
    file: &File,
    source: &File,
    pages: impl Iterator<Item = (u64, &'a [u8])>,
    signed: u64,
    signature: &'a [u8],
    fresh: bool,
    zeros: &[(u64, u64)],
) -> io::Result<Vec<std::ops::Range<usize>>> {
    write_signed_pages(
        file,
        source,
        pages,
        signed,
        (signature, std::slice::from_ref(&(0..signature.len()))),
        fresh,
        zeros,
    )
}

/// Write changed image pages and selected runs of the final signature.
/// Omitted bytes must already match the predecessor. On Darwin, `fresh`
/// requires an empty inode and rewrites untouched bytes from `source` too.
pub fn write_signed_pages<'a>(
    file: &File,
    source: &File,
    pages: impl Iterator<Item = (u64, &'a [u8])>,
    signed: u64,
    (signature, runs): (&'a [u8], &[std::ops::Range<usize>]),
    fresh: bool,
    zeros: &[(u64, u64)],
) -> io::Result<Vec<std::ops::Range<usize>>> {
    let len =
        signed.checked_add(signature.len() as u64).ok_or_else(|| io::Error::other("signed image size overflow"))?;
    if runs.iter().any(|run| signature.get(run.clone()).is_none()) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "write exceeds signature"));
    }
    // A final body page can straddle the signature and overwrite retained
    // slots. Stop at the code limit before appending any signature runs.
    let body = pages
        .map(|(at, bytes)| (at, &bytes[..signed.saturating_sub(at).min(bytes.len() as u64) as usize]))
        .filter(|(_, bytes)| !bytes.is_empty());
    let writes = body.chain(runs.iter().map(|run| (signed + run.start as u64, &signature[run.clone()])));
    #[cfg(target_os = "macos")]
    {
        if fresh && zeros.iter().any(|&(_, end)| end > signed) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "zero range exceeds signed body"));
        }
        let writes: Vec<_> = writes.collect();
        let dirty = writes.iter().map(|(at, bytes)| *at as usize..*at as usize + bytes.len()).collect();
        if fresh {
            rewrite_with_zeros(file, source, &writes, len, zeros)?;
        } else {
            write(file, source, &writes, len)?;
        }
        Ok(dirty)
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = (source, fresh, zeros);
        bald_output_patch_write::write_ranges(file, writes, Some(len))
    }
}

/// Populate a fresh, empty inode sequentially when a dense signed patch would
/// COW most of a clone. Reads are bounded; write order remains last-wins.
#[cfg(target_os = "macos")]
pub fn rewrite(file: &File, source: &File, writes: &[(u64, &[u8])], len: u64) -> io::Result<()> {
    rewrite_with_zeros(file, source, writes, len, &[])
}

/// As `rewrite`, with sorted, disjoint ranges proved to be zero in the
/// final signed image. Only whole covered batches omit their source reads.
#[cfg(target_os = "macos")]
pub fn rewrite_with_zeros(
    file: &File,
    source: &File,
    writes: &[(u64, &[u8])],
    len: u64,
    zeros: &[(u64, u64)],
) -> io::Result<()> {
    use std::os::unix::fs::FileExt as _;
    const BATCH: u64 = 1 << 20;
    let mut pieces = Vec::new();
    for (order, &(mut at, mut bytes)) in writes.iter().enumerate() {
        if at.checked_add(bytes.len() as u64).is_none_or(|end| end > len) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "patch exceeds image"));
        }
        while !bytes.is_empty() {
            let base = at / BATCH * BATCH;
            let count = bytes.len().min((BATCH - (at - base)) as usize);
            pieces.push((base, order, (at - base) as usize, &bytes[..count]));
            at += count as u64;
            bytes = &bytes[count..];
        }
    }
    pieces.sort_unstable_by_key(|&(base, order, _, _)| (base, order));
    let mut last = 0;
    for &(from, to) in zeros {
        if from > to || from < last || to > len {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid verified zero range"));
        }
        last = to;
    }
    let source_len = source.metadata()?.len();
    // SAFETY: the predecessor inode is read-only for this fresh rewrite and
    // remains open until every write has finished.
    let mapped = (source_len >= BATCH).then(|| unsafe { memmap2::Mmap::map(source) }.ok()).flatten();
    let mut cursor = 0;
    let mut bytes = vec![0; BATCH.min(len) as usize];
    let zero = vec![0; bytes.len()];
    let mut zero_cursor = 0;
    for base in (0..len).step_by(BATCH as usize) {
        bytes.resize(BATCH.min(len - base) as usize, 0);
        let stop = cursor + pieces[cursor..].iter().take_while(|piece| piece.0 == base).count();
        while zero_cursor < zeros.len() && zeros[zero_cursor].1 <= base {
            zero_cursor += 1;
        }
        if zeros.get(zero_cursor).is_some_and(|&(from, to)| from <= base && base + bytes.len() as u64 <= to) {
            cursor = stop;
            continue;
        }
        if dense::write(file, base, &pieces[cursor..stop], &zero[..bytes.len()])? {
            cursor = stop;
            continue;
        }
        let present = source_len.saturating_sub(base).min(bytes.len() as u64) as usize;
        if cursor == stop
            && let Some(mapped) = &mapped
        {
            if present != 0 {
                let original = &mapped[base as usize..base as usize + present];
                if original != &zero[..present] {
                    file.write_all_at(original, base)?;
                }
            }
            continue;
        }
        bytes.fill(0);
        let mut covered = 0;
        for &(_, _, start, patch) in pieces[cursor..].iter().take_while(|piece| piece.0 == base) {
            if start <= covered {
                covered = covered.max(start + patch.len());
            }
        }
        if covered < bytes.len() {
            if let Some(mapped) = &mapped {
                if present != 0 {
                    bytes[..present].copy_from_slice(&mapped[base as usize..base as usize + present]);
                }
            } else {
                source.read_exact_at(&mut bytes[..present], base)?;
            }
        }
        while cursor < pieces.len() && pieces[cursor].0 == base {
            let (_, _, start, patch) = pieces[cursor];
            bytes[start..start + patch.len()].copy_from_slice(patch);
            cursor += 1;
        }
        // A fresh inode already reads as zero in unwritten ranges. Large
        // incremental reserves can stay sparse instead of allocating and
        // writing megabytes that contain no live bytes.
        if bytes.as_slice() != &zero[..bytes.len()] {
            file.write_all_at(&bytes, base)?;
        }
    }
    file.set_len(len)
}

/// Hold `file` against in-place replacement until it is closed. Every
/// reader that maps the file must take the lock before mapping it.
/// A file system without locks has none for the writer either.
pub fn hold(file: &File) -> bool {
    if !cfg!(any(target_os = "linux", target_os = "macos")) {
        return true;
    }
    match file.try_lock_shared() {
        Ok(()) => true,
        Err(std::fs::TryLockError::WouldBlock) => false,
        Err(std::fs::TryLockError::Error(error)) => error.kind() == io::ErrorKind::Unsupported,
    }
}

/// Open a regular, single-link file exclusively for a checksummed update.
/// Check the old bytes through this handle before writing. Readers must
/// use [`hold`] and a failed lock requires replacement by rename.
pub fn lock_unique(path: &Path) -> Option<File> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
        let flags = libc::O_NOFOLLOW | libc::O_NONBLOCK;
        let file = File::options().read(true).write(true).custom_flags(flags).open(path).ok()?;
        file.try_lock().ok()?;
        let metadata = file.metadata().ok()?;
        (metadata.is_file() && metadata.nlink() == 1).then_some(file)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let _ = path;
        None
    }
}

/// Replace `path`, whose bytes are `old`, with `new`. The file must seal its
/// bytes with a checksum, as a crash can leave a write in place half done.
///
/// On Linux and macOS write only differing blocks under an exclusive
/// lock. If a reader holds the old file, replace it by rename (on macOS
/// using a clone where possible). Keeping the inode also keeps hot pages
/// of the incremental state in memory for the next link.
pub fn replace_changed(path: &Path, old: &[u8], new: &[u8]) -> io::Result<()> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    if let Some(result) = changed::Update::between(old, new).replace(path) {
        return result;
    }
    let _ = old;
    bald_atomic_write::replace(path, new)
}

/// A complete replacement or selected fields of the same-length,
/// checksummed cache file. Fields include the new checksum.
pub enum MappedUpdate {
    Whole(Vec<u8>),
    /// An initial field at byte zero may hold a stamp outside the checksum.
    /// Publish that field last when writing in place.
    Fields(Vec<(usize, Vec<u8>)>),
}

impl MappedUpdate {
    /// Update a [held](hold) mapping as in [`replace_mapped`]. Check every
    /// field before writing. Fields must be ordered and disjoint. No other
    /// mapping may rely on this handle's lock, which may be released here.
    pub fn replace(self, path: &Path, held: File, old: memmap2::Mmap) -> io::Result<()> {
        let fields = match self {
            Self::Whole(bytes) => return replace_mapped(path, held, old, &bytes),
            Self::Fields(fields) => fields,
        };
        let mut end = 0;
        for (start, bytes) in &fields {
            if *start < end || *start > old.len() || bytes.len() > old.len() - start {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid cache update"));
            }
            end = start + bytes.len();
        }
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        return changed::fields(path, held, old, &fields);
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let mut next = old.to_vec();
            drop(old);
            drop(held);
            for (at, bytes) in fields {
                next[at..at + bytes.len()].copy_from_slice(&bytes);
            }
            bald_atomic_write::replace(path, &next)
        }
    }
}

/// [`replace_changed`] for a mapping of a [held](hold) file. Finish all
/// comparisons under the read lock, then unmap before releasing it. Another
/// writer can take the lock and even shorten the file as soon as we let go.
pub fn replace_mapped(path: &Path, held: File, old: memmap2::Mmap, new: &[u8]) -> io::Result<()> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    let update = changed::Update::between(&old, new);
    drop(old);
    drop(held);
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    if let Some(result) = update.replace(path) {
        return result;
    }
    bald_atomic_write::replace(path, new)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod changed;

#[cfg(test)]
mod adoption {
    use super::fresh_executable;

    #[test]
    fn abandonment_removes_only_the_original_entry() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("work");
        drop(fresh_executable(&path).unwrap());
        assert!(!path.exists());

        let ready = fresh_executable(&path).unwrap();
        let moved = directory.path().join("moved");
        std::fs::rename(&path, &moved).unwrap();
        std::fs::write(&path, b"replacement").unwrap();
        drop(ready);
        assert!(moved.exists());
        assert_eq!(std::fs::read(&path).unwrap(), b"replacement");
    }

    #[test]
    fn adoption_keeps_the_open_file_and_its_entry() {
        use std::io::Write as _;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("work");
        let mut file = fresh_executable(&path).unwrap().into_file();
        file.write_all(b"adopted").unwrap();
        drop(file);
        assert_eq!(std::fs::read(&path).unwrap(), b"adopted");
        bald_output_stage::cleanup::forget(&path);
    }
}
