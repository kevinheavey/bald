//! Prepared copy-on-write files, owned until an output transaction adopts them.
pub mod cleanup;
#[cfg(target_os = "macos")]
mod dense;

use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};

pub struct Ready {
    file: Option<File>,
    path: PathBuf,
    _staging: Option<bald_output_stage::staging::Staging>,
}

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
pub fn copy<const EXECUTABLE: bool>(source: &File, path: &Path) -> io::Result<Option<Ready>> {
    #[cfg(target_os = "macos")]
    {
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
    #[cfg(not(target_os = "macos"))]
    {
        let _ = (source, path);
        Ok(None)
    }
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

type Cloned = io::Result<Option<Ready>>;
type CloneJob = Box<dyn FnOnce() -> Cloned + Send>;
type ClaimSlot = std::sync::Arc<bald_par::Mutex<Option<CloneJob>>>;

/// An executable inode being prepared on the pool. Whoever claims the job
/// first runs it: a worker, or the waiter when no worker has started it (a
/// one-worker pool, or several concurrent library links, must not wait on a
/// queued clone). So a waiter never runs other queued jobs, and finishing or
/// dropping needs no `Par`.
pub struct Pending(Option<(ClaimSlot, std::sync::mpsc::Receiver<Cloned>)>);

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

impl Drop for Pending {
    fn drop(&mut self) {
        if let Some((slot, receive)) = self.0.take() {
            // A declined proof still waits for and removes its private clone.
            let _ = wait(&slot, receive);
        }
    }
}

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

/// Write changed image pages followed by their signature: positioned writes
/// outside Darwin (`bald_output_patch_write::write_ranges`). On Darwin
/// `fresh` requires an empty inode and rewrites untouched bytes from
/// `source` as well.
pub fn write_pages<'a>(
    file: &File,
    source: &File,
    pages: impl Iterator<Item = (u64, &'a [u8])>,
    signed: u64,
    signature: &'a [u8],
    fresh: bool,
    zeros: &[(u64, u64)],
) -> io::Result<Vec<std::ops::Range<usize>>> {
    #[cfg(target_os = "macos")]
    if fresh && zeros.iter().any(|&(_, end)| end > signed) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "zero range exceeds signed body"));
    }
    #[cfg(target_os = "macos")]
    {
        let mut dirty = Vec::new();
        // Overlay pages can straddle the signature. Its complete final
        // bytes follow separately; truncate body pages at the code limit.
        let writes: Vec<_> = pages
            .map(|(at, bytes)| (at, &bytes[..bytes.len().min(signed.saturating_sub(at) as usize)]))
            .filter(|(_, bytes)| !bytes.is_empty())
            .chain(std::iter::once((signed, signature)))
            .collect();
        dirty.extend(writes.iter().map(|(at, bytes)| *at as usize..*at as usize + bytes.len()));
        if fresh {
            rewrite_with_zeros(file, source, &writes, signed + signature.len() as u64, zeros)?;
        } else {
            write(file, source, &writes, signed + signature.len() as u64)?;
        }
        Ok(dirty)
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = (source, fresh, zeros);
        bald_output_patch_write::write_ranges(
            file,
            pages.chain(std::iter::once((signed, signature))),
            Some(signed + signature.len() as u64),
        )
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

/// Hold `file` against [`replace_changed`] writing it in place, for as long
/// as it is open: what maps a file so replaced must, before it reads any of
/// it. False while a writer has it, whose bytes are then in no fixed state.
/// Elsewhere than macOS nothing is written in place. A file system without
/// locks has none for the writer either.
pub fn hold(file: &File) -> bool {
    !cfg!(target_os = "macos") || !matches!(file.try_lock_shared(), Err(std::fs::TryLockError::WouldBlock))
}

/// Replace `path`, whose bytes are `old`, with `new`. The file must seal its
/// bytes with a checksum, as a crash can leave a write in place half done.
///
/// On macOS only the blocks that differ are written: in place, or if anyone
/// [`hold`]s the file, to a clone renamed over it. A cache file rewritten
/// after every link (a UUID and a checksum changed) then costs a few blocks,
/// not its whole length. The clone is a new inode, none of whose pages are
/// in memory, so the next link read all 119 MB of rust-analyzer's state from
/// disk; written in place, what did not change stays in the page cache.
/// Elsewhere, or when neither can be done, the whole of `new` is written.
pub fn replace_changed(path: &Path, old: &[u8], new: &[u8]) -> io::Result<()> {
    #[cfg(target_os = "macos")]
    if let Some(result) = changed::replace(path, old, new) {
        return result;
    }
    let _ = old;
    bald_atomic_write::replace(path, new)
}

#[cfg(target_os = "macos")]
mod changed {
    use std::fs::File;
    use std::io;
    use std::os::unix::fs::FileExt as _;
    use std::path::Path;

    /// Blocks compared and written whole: APFS copies a cloned file's
    /// blocks at this size on write.
    const BLOCK: usize = 16 << 10;

    /// None when the file is not `old`, or can be neither locked nor cloned;
    /// the caller writes it whole.
    pub(super) fn replace(path: &Path, old: &[u8], new: &[u8]) -> Option<io::Result<()>> {
        if let Some(file) = lock_to_write(path, old) {
            return Some(write_changed(&file, old, new));
        }
        let source = File::open(path).ok()?;
        // Another writer may be cutting short the very file `old` maps.
        if !super::hold(&source) {
            return None;
        }
        if source.metadata().ok()?.len() != old.len() as u64 {
            return None;
        }
        let mut name = path.as_os_str().to_owned();
        name.push(format!(".{}.{}.clone", std::process::id(), unique()));
        let temporary = std::path::PathBuf::from(name);
        if !super::clone_to(&source, &temporary).ok()? {
            return None;
        }
        let result = (File::options().write(true).open(&temporary))
            .and_then(|file| write_changed(&file, old, new))
            .and_then(|()| std::fs::rename(&temporary, path));
        if result.is_err() {
            let _ = std::fs::remove_file(&temporary);
        }
        Some(result)
    }

    /// The file at `path`, locked against everyone who holds it, if it is
    /// still `old` and has no other name whose bytes would change too.
    fn lock_to_write(path: &Path, old: &[u8]) -> Option<File> {
        use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
        let flags = libc::O_NOFOLLOW | libc::O_NONBLOCK;
        let file = File::options().read(true).write(true).custom_flags(flags).open(path).ok()?;
        file.try_lock().ok()?;
        let metadata = file.metadata().ok()?;
        if !metadata.is_file() || metadata.nlink() != 1 || metadata.len() != old.len() as u64 {
            return None;
        }
        // Another link may have renamed its own file here: a cache file's
        // first and last bytes, its identity and its checksum, tell.
        let count = old.len().min(4096);
        let mut end = vec![0; count];
        for at in [0, old.len() - count] {
            file.read_exact_at(&mut end, at as u64).ok()?;
            if end != old[at..at + count] {
                return None;
            }
        }
        Some(file)
    }

    /// Write what of `new` differs from `old`, which `file` holds and may
    /// be mapped from: every comparison comes before the first write.
    fn write_changed(file: &File, old: &[u8], new: &[u8]) -> io::Result<()> {
        let mut runs = Vec::new();
        let common = old.len().min(new.len());
        let mut at = 0;
        while at < common {
            let end = (at + BLOCK).min(common);
            if old[at..end] != new[at..end] {
                // Runs of differing blocks go in one write.
                let mut run = end;
                while run < common && old[run..(run + BLOCK).min(common)] != new[run..(run + BLOCK).min(common)] {
                    run = (run + BLOCK).min(common);
                }
                runs.push((at, run));
                at = run;
            } else {
                at = end;
            }
        }
        runs.push((common, new.len()));
        for (from, to) in runs {
            file.write_all_at(&new[from..to], from as u64)?;
        }
        file.set_len(new.len() as u64)
    }

    fn unique() -> u64 {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    }
}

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
