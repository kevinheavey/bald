//! The last output of a build that links to `<name>.tmp` and then renames
//! it to `<name>` (Firedancer's `-o $@.tmp && mv $@.tmp $@`). The rename
//! keeps the file's whole identity, so the file at `<name>` is still the
//! output a relink cache describes while the build leaves it alone.
//!
//! A small one is copied back to `<name>.tmp` and the copy patched: the
//! build's file is untouched until the build renames over it. A larger one
//! is moved back instead, and patched where it is: copying, checking and
//! digesting firedancer-dev's 63 MB took 150 ms against a 58 ms link in
//! full. `<name>` is then missing while the link runs; a link that fails
//! puts it back, unless the patch had begun to write it ([`Rollback::put_back`]).
//!
//! The build may have changed the mode of its file (`chmod a-w`, `install -m
//! 644`), while a full link makes `<name>.tmp` anew: so does this one.

#[cfg(target_os = "linux")]
mod interrupt;
use bald_input_name::MetadataIdentity;
#[cfg(target_os = "linux")]
use bald_output_restored::Kept;
use bald_output_restored::Made;
use bald_par::Mutex;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

/// The largest renamed output copied back to patch; a larger one is moved.
/// Copying costs about a millisecond per 1.5 MB, little against a link of
/// a few MB.
pub const MAX_BYTES: u64 = 4 << 20;

/// One link's cleanup owns this slot. Workers can arm it but only the
/// owner can consume it, after the link has joined its workers.
#[derive(Default)]
pub struct Rollback {
    moved: Mutex<Option<Box<MovedOutput>>>,
    /// The build deletes this output before each link, and a copy is kept
    /// beside its cache (`bald_output_retain::apart`).
    apart: AtomicBool,
    /// The file made from that copy.
    restored: Mutex<Option<MetadataIdentity>>,
    /// The outputs that the build had deleted and this link put back: if it
    /// fails, it leaves none of them.
    made: Mutex<Vec<Made>>,
    /// See [`Rollback::simple`].
    simple: bool,
}

struct MovedOutput {
    output: PathBuf,
    previous: PathBuf,
    identity: MetadataIdentity,
    changed: Option<u64>,
    /// The mode the build gave it, if the link changed that.
    mode: Option<std::fs::Permissions>,
    digest: bald_cache_output_identity::OutputDigest,
}

/// Only a verified output may be published under its old name.
struct Unwritten(Box<MovedOutput>);

impl MovedOutput {
    fn unwritten(self: Box<Self>, par: &bald_par::Par) -> Option<Unwritten> {
        let md = std::fs::symlink_metadata(&self.output).ok()?;
        // Recheck the seal on failure only. On coarse filesystems even
        // ctime may not distinguish a patch from the preceding rename.
        (md.is_file()
            && bald_input_name::metadata_identity(&md) == self.identity
            && self.changed == Some(bald_input_name::change_time_ns(&md))
            && bald_input_cache_io::output_digest::holds(par, &self.output, self.identity.size, self.digest, None))
        .then_some(Unwritten(self))
    }
}

impl Unwritten {
    fn put_back(self) -> bool {
        rename_new(&self.0.output, &self.0.previous)
            && self.0.mode.is_none_or(|mode| std::fs::set_permissions(&self.0.previous, mode).is_ok())
    }
}

/// Run `restore`, through [`Rollback::restoring`] if the link has a rollback.
pub fn restoring(rollback: Option<&Rollback>, output: &Path, restore: impl FnOnce() -> bool) -> bool {
    match rollback {
        Some(rollback) => rollback.restoring(output, restore),
        None => restore(),
    }
}

/// Move the kept copy `from`, which `metadata` describes, to `output`, where
/// there is no file. If the link then fails it goes back, given a `seal`
/// ([`Kept`]), or else it goes. As cheap as the rename alone.
#[cfg(target_os = "linux")]
pub fn moving(
    rollback: Option<&Rollback>,
    (from, metadata): (&Path, &std::fs::Metadata),
    output: &Path,
    seal: Option<fn(&Path) -> bool>,
) -> bool {
    let Some(rollback) = rollback else { return std::fs::rename(from, output).is_ok() };
    rollback.handle_signals();
    let Ok(_change) = bald_output_stage::cleanup::WorkingFileGuard::brief() else { return false };
    let kept = seal.and_then(|seal| Kept::new(from, metadata, seal));
    let Some(made) = Made::moving(from, metadata, output, kept) else { return false };
    if std::fs::rename(from, output).is_err() {
        made.keep();
        return false;
    }
    rollback.made.with(|noted| noted.push(made));
    true
}

impl Rollback {
    /// Of a link that looks for its output under no other name, and handles
    /// signals only once it has put an output back.
    pub fn simple() -> Self {
        Self { simple: true, ..Self::default() }
    }
    pub fn finds_renamed(&self) -> bool {
        !self.simple
    }
    fn handle_signals(&self) {
        if self.simple {
            bald_output_stage::cleanup::remove_working_files_on_interrupt();
        }
    }
    pub fn keep_apart(&self, keep: bool) {
        self.apart.store(keep, Ordering::Relaxed);
    }
    pub fn keeps_apart(&self) -> bool {
        self.apart.load(Ordering::Relaxed)
    }
    /// Note the file this link made from the copy. Always true.
    pub fn note_restored(&self, made: MetadataIdentity) -> bool {
        self.restored.with(|restored| *restored = Some(made));
        true
    }
    /// Run `restore`, which puts a file at `output` where there is none, and
    /// note the file: if this link fails, it goes. Interrupts wait meanwhile.
    pub fn restoring(&self, output: &Path, restore: impl FnOnce() -> bool) -> bool {
        self.handle_signals();
        let Ok(_change) = bald_output_stage::cleanup::WorkingFileGuard::new() else { return false };
        if !restore() {
            return false;
        }
        // The build's own file, moved here, goes back to its name instead.
        if self.moved.with(|moved| moved.as_ref().is_some_and(|moved| moved.output == output)) {
            return true;
        }
        self.made.with(|noted| noted.extend(Made::at(output)));
        true
    }
    pub fn has_restored(&self) -> bool {
        self.restored.with(|restored| restored.is_some())
    }
    /// The link is good: an interrupt from here on leaves its outputs.
    pub fn keep_restored(&self) {
        self.made.with(|made| {
            if made.is_empty() {
                return;
            }
            #[cfg(windows)]
            let _change = bald_output_stage::cleanup::WorkingFileGuard::new();
            made.iter().for_each(Made::keep);
            // A handler that began before that may still remove them.
            bald_output_stage::cleanup::wait_for_active_interrupt();
        });
    }
    /// The `result` of a link that wrote `output`, which it restored in vain if it failed.
    pub fn end<T, E>(&self, result: Result<T, E>, output: &Path) -> Result<T, E> {
        if result.is_err() {
            self.remove_restored(output);
        }
        result
    }
    /// After a failed link: the outputs it restored were gone when it began,
    /// so they go too, whatever the linker it stands for does with an old
    /// output. Another link's file at such a name stays. Whether the kept copy
    /// of `output` is as it was before the link, for the next one to restore.
    pub fn remove_restored(&self, output: &Path) -> bool {
        let mut back = false;
        for made in self.made.with(std::mem::take) {
            let main = made.path() == output;
            back |= made.remove() && main;
        }
        let Some(made) = self.restored.with(Option::take) else { return back };
        let ours = std::fs::symlink_metadata(output).is_ok_and(|metadata| {
            let now = bald_input_name::metadata_identity(&metadata);
            (now.device, now.inode) == (made.device, made.inode)
        });
        if ours {
            let _ = std::fs::remove_file(output);
        }
        // That was a copy of the copy.
        ours
    }
    pub fn put_back(self, par: &bald_par::Par) -> bool {
        self.moved.into_inner().and_then(|moved| moved.unwritten(par)).is_some_and(Unwritten::put_back)
    }
}

/// Rename changes ctime, so the file identity alone cannot rule out a
/// same-size rewrite. Keep verified chunks for the patch to update.
pub fn checked(
    par: &bald_par::Par,
    rollback: &Rollback,
    output: &Path,
    recorded: bald_cache_output_identity::CacheOutputIdentity,
    digests: Option<&bald_input_cache_io::output_digest::OutputDigests>,
) -> bool {
    let expected = recorded.identity();
    let Some((digest, previous)) = recorded.digest().zip(previous(output)) else { return false };
    if previous_identity(output) != Some(expected)
        || !bald_input_cache_io::output_digest::holds(par, &previous, expected.size, digest, digests)
        || previous_identity(output) != Some(expected)
    {
        return false;
    }
    if expected.size <= MAX_BYTES {
        return copy(&previous, output, expected);
    }
    rollback.moved.with(|noted| {
        if noted.is_some() {
            return false;
        }
        #[cfg(target_os = "linux")]
        let Ok(_change) = bald_output_stage::cleanup::WorkingFileGuard::new() else { return false };
        if !rename_new(&previous, output) {
            return false;
        }
        let Ok(mode) = renew_mode(output) else {
            rename_new(output, &previous);
            return false;
        };
        #[cfg(target_os = "linux")]
        let changed = interrupt::remember(output, &previous, mode.as_ref());
        #[cfg(not(target_os = "linux"))]
        let changed = std::fs::symlink_metadata(output).ok().map(|md| bald_input_name::change_time_ns(&md));
        let output = output.to_owned();
        *noted = Some(Box::new(MovedOutput { output, previous, identity: expected, changed, mode, digest }));
        true
    })
}

/// The mode a full link gives an output with the bytes of `file`, if that is
/// not what `file` has. Only an ELF output tells whether it is executable.
#[cfg(unix)]
fn new_mode(file: &std::fs::File) -> std::io::Result<Option<std::fs::Permissions>> {
    use std::os::unix::fs::{FileExt as _, PermissionsExt as _};
    let mut header = [0; 18];
    if file.read_exact_at(&mut header, 0).is_err() || header[..4] != *b"\x7fELF" {
        return Ok(None);
    }
    let relocatable = matches!(header[16..], [1, 0] | [0, 1]);
    let mode = bald_output_stage::output_mode(!relocatable);
    let now = file.metadata()?.permissions().mode() & 0o7777;
    Ok((now != mode).then(|| std::fs::Permissions::from_mode(mode)))
}

/// Give `output` the mode of a new one, and return the one it had.
#[cfg(unix)]
fn renew_mode(output: &Path) -> std::io::Result<Option<std::fs::Permissions>> {
    let file = std::fs::File::open(output)?;
    let Some(mode) = new_mode(&file)? else { return Ok(None) };
    let was = file.metadata()?.permissions();
    file.set_permissions(mode)?;
    Ok(Some(was))
}

#[cfg(not(unix))]
fn renew_mode(_output: &Path) -> std::io::Result<Option<std::fs::Permissions>> {
    Ok(None)
}

/// Where the build renamed the last output linked as `output`: `<name>` for
/// `<name>.tmp`, `None` for any other output name.
pub fn previous(output: &Path) -> Option<PathBuf> {
    let name = output.file_name()?.to_str()?.strip_suffix(".tmp").filter(|name| !name.is_empty())?;
    Some(output.with_file_name(name))
}

/// The identity of the file the last output was renamed to, while `output`
/// is gone and that file can be copied back (small enough) or moved back
/// (no other name for it would see the patch).
pub fn previous_identity(output: &Path) -> Option<MetadataIdentity> {
    if cfg!(windows) || std::fs::symlink_metadata(output).is_ok() {
        return None;
    }
    let (metadata, identity) = bald_input_cache_io::stat_path(&previous(output)?)?;
    (metadata.is_file() && (identity.size <= MAX_BYTES || single_link(&metadata))).then_some(identity)
}

#[cfg(unix)]
fn single_link(metadata: &std::fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt as _;
    metadata.nlink() == 1
}

#[cfg(not(unix))]
fn single_link(_: &std::fs::Metadata) -> bool {
    false
}

/// Rename `from` to `to` only if `to` does not exist.
fn rename_new(from: &Path, to: &Path) -> bool {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use nix::fcntl::{AT_FDCWD, RenameFlags, renameat2};
        renameat2(AT_FDCWD, from, AT_FDCWD, to, RenameFlags::RENAME_NOREPLACE).is_ok()
    }
    #[cfg(all(target_os = "linux", not(target_env = "gnu")))]
    {
        use nix::NixPath as _;
        // Keep short paths on the stack, just as on glibc.
        matches!(from.with_nix_path(|a| to.with_nix_path(|b| interrupt::rename_new(a, b))), Ok(Ok(true)))
    }
    #[cfg(not(target_os = "linux"))]
    {
        std::fs::symlink_metadata(to).is_err() && std::fs::rename(from, to).is_ok()
    }
}

#[cfg(unix)]
struct CreatedCopy<'a> {
    path: &'a Path,
    file: std::fs::File,
    complete: bool,
}

#[cfg(unix)]
impl Drop for CreatedCopy<'_> {
    fn drop(&mut self) {
        use std::os::unix::fs::MetadataExt as _;
        if !self.complete
            && let Ok(ours) = self.file.metadata()
            && let Ok(now) = std::fs::symlink_metadata(self.path)
            && (ours.dev(), ours.ino()) == (now.dev(), now.ino())
        {
            let _ = std::fs::remove_file(self.path);
        }
    }
}

#[cfg(unix)]
/// A new file at `to` with `from`'s bytes, `from` unchanged throughout. Holes, and pages of zeros, stay holes: an incremental
/// output's patch room is about half of it, and writing it doubled the copy
/// (1.9 ms instead of 1.0 for a 2.9 MB Firedancer test). A copy keeps the
/// room a hole, so the next copy of it need not even read it.
fn copy(from: &Path, to: &Path, expected: MetadataIdentity) -> bool {
    use std::os::unix::fs::FileExt as _;
    const PAGE: u64 = 4096;
    let Ok(source) = std::fs::File::open(from) else {
        return false;
    };
    let same = |file: &std::fs::File| {
        file.metadata().is_ok_and(|metadata| bald_input_name::metadata_identity(&metadata) == expected)
    };
    if !same(&source) {
        return false;
    }
    let Ok(destination) = std::fs::File::options().write(true).create_new(true).open(to) else {
        return false;
    };
    let mut created = CreatedCopy { path: to, file: destination, complete: false };
    let destination = &created.file;
    let zero = |page: &[u8]| page.iter().all(|&byte| byte == 0);
    let mut buffer = Vec::new();
    for (start, end) in data(&source, expected.size) {
        buffer.resize((end - start) as usize, 0);
        if source.read_exact_at(&mut buffer, start).is_err() {
            return false;
        }
        // Write each run of pages that are not all zeros.
        let pages: Vec<&[u8]> = buffer.chunks(PAGE as usize).collect();
        let mut page = 0;
        while page < pages.len() {
            let run = pages[page..].iter().take_while(|bytes| !zero(bytes)).count();
            if run > 0 {
                let at = page * PAGE as usize;
                let len = pages[page..page + run].iter().map(|bytes| bytes.len()).sum::<usize>();
                if destination.write_all_at(&buffer[at..at + len], start + at as u64).is_err() {
                    return false;
                }
            }
            page += run.max(1);
        }
    }
    created.complete = destination.set_len(expected.size).is_ok()
        && same(&source)
        && source.metadata().is_ok_and(|metadata| {
            let mode = new_mode(&source).map(|mode| mode.unwrap_or_else(|| metadata.permissions()));
            // The time too: the patch knows the image it was proved for by it.
            mode.is_ok_and(|mode| destination.set_permissions(mode).is_ok())
                && metadata.modified().is_ok_and(|time| destination.set_modified(time).is_ok())
        });
    created.complete
}

#[cfg(unix)]
/// The ranges of `file` that hold data, page-aligned, by `SEEK_DATA` and
/// `SEEK_HOLE`; all of it where those are unsupported.
fn data(file: &std::fs::File, size: u64) -> Vec<(u64, u64)> {
    use nix::errno::Errno;
    use nix::unistd::{Whence, lseek};
    #[cfg(target_os = "linux")]
    if bald_output_policy::on_zfs(file) {
        return vec![(0, size)];
    }
    let mut ranges = Vec::new();
    let mut at = 0;
    while at < size {
        let Ok(offset) = libc::off_t::try_from(at) else {
            return vec![(0, size)];
        };
        let start = match lseek(file, offset, Whence::SeekData) {
            Ok(start) => start,
            Err(Errno::ENXIO) => break,
            Err(_) => return vec![(0, size)],
        };
        let end = lseek(file, start, Whence::SeekHole).map_or(size, |hole| (hole as u64).min(size));
        if end <= start as u64 {
            return vec![(0, size)];
        }
        ranges.push((start as u64, end));
        at = end;
    }
    ranges
}

/// Windows keeps no renamed outputs ([`previous_identity`]).
#[cfg(not(unix))]
fn copy(_from: &Path, _to: &Path, _expected: MetadataIdentity) -> bool {
    false
}

#[cfg(all(test, unix))]
mod tests {
    use super::{MAX_BYTES, Rollback, previous, previous_identity};
    fn restore(output: &std::path::Path, expected: bald_input_name::MetadataIdentity) -> bool {
        previous_identity(output) == Some(expected) && super::copy(&previous(output).unwrap(), output, expected)
    }
    use std::path::Path;

    #[test]
    fn only_a_tmp_output_names_a_renamed_file() {
        assert_eq!(previous(Path::new("out/app.tmp")).as_deref(), Some(Path::new("out/app")));
        assert_eq!(previous(Path::new("app")), None);
        assert_eq!(previous(Path::new(".tmp")), None);
    }

    #[test]
    fn restores_an_exact_copy_and_only_of_the_same_file() {
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        std::fs::write(&tmp, b"linked output").unwrap();
        let expected = bald_input_cache_io::stat_path(&tmp).unwrap().1;
        std::fs::rename(&tmp, &app).unwrap();
        assert_eq!(previous_identity(&tmp), Some(expected));
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), b"linked output");
        assert_eq!(std::fs::read(&app).unwrap(), b"linked output");
        // The output exists now: nothing to restore.
        assert!(!restore(&tmp, expected));
        // Another file under the name, though of the same bytes and time, is
        // not the output. (The old one stays until then, so its inode cannot
        // be reused.)
        std::fs::remove_file(&tmp).unwrap();
        let other = dir.path().join("other");
        std::fs::write(&other, b"linked output").unwrap();
        let modified = std::fs::metadata(&app).unwrap().modified().unwrap();
        std::fs::File::options().write(true).open(&other).unwrap().set_modified(modified).unwrap();
        std::fs::rename(&other, &app).unwrap();
        assert!(!restore(&tmp, expected));
        assert!(!tmp.exists());
    }

    #[test]
    fn zero_pages_read_back_as_zeros() {
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        let mut bytes = vec![0u8; 5 * 4096 + 100];
        bytes[10] = 1;
        bytes[3 * 4096 + 7] = 2;
        *bytes.last_mut().unwrap() = 3;
        std::fs::write(&tmp, &bytes).unwrap();
        let expected = bald_input_cache_io::stat_path(&tmp).unwrap().1;
        std::fs::rename(&tmp, &app).unwrap();
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), bytes);
        let zeros = vec![0u8; 3 * 4096];
        std::fs::write(&app, &zeros).unwrap();
        std::fs::remove_file(&tmp).unwrap();
        let expected = bald_input_cache_io::stat_path(&app).unwrap().1;
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), zeros);
    }

    #[test]
    fn holes_are_copied_as_zeros() {
        use std::os::unix::fs::FileExt as _;
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        let file = std::fs::File::create(&tmp).unwrap();
        file.set_len(9 * 4096 + 5).unwrap();
        file.write_all_at(b"head", 0).unwrap();
        file.write_all_at(b"middle", 5 * 4096 + 1).unwrap();
        drop(file);
        let bytes = std::fs::read(&tmp).unwrap();
        let expected = bald_input_cache_io::stat_path(&tmp).unwrap().1;
        std::fs::rename(&tmp, &app).unwrap();
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), bytes);
    }

    #[test]
    fn a_large_renamed_output_is_moved_back_and_put_back_if_unwritten() {
        bald_test_support_par::par(large_renamed_output);
    }

    fn large_renamed_output(par: &bald_par::Par) {
        use bald_cache_output_identity::CacheOutputIdentity;
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("big.tmp"), dir.path().join("big"));
        std::fs::File::create(&tmp).unwrap().set_len(MAX_BYTES + 1).unwrap();
        let expected = bald_input_cache_io::stat_path(&tmp).unwrap().1;
        std::fs::rename(&tmp, &app).unwrap();
        // Another name for it would see the patch: neither moved nor copied.
        std::fs::hard_link(&app, dir.path().join("other")).unwrap();
        assert_eq!(previous_identity(&tmp), None);
        std::fs::remove_file(dir.path().join("other")).unwrap();
        let seal = CacheOutputIdentity::new(expected, 0)
            .with_digest(bald_input_cache_io::output_digest::take(par, &app, None, None));
        let rollback = Rollback::default();
        assert!(super::checked(par, &rollback, &tmp, seal, None));
        assert!(!app.exists() && bald_input_cache_io::stat_path(&tmp).unwrap().1 == expected);
        assert!(!Rollback::default().put_back(par));
        assert!(rollback.put_back(par));
        assert!(!tmp.exists() && bald_input_cache_io::stat_path(&app).unwrap().1 == expected);
        let rollback = Rollback::default();
        assert!(super::checked(par, &rollback, &tmp, seal, None));
        let mut file = std::fs::OpenOptions::new().write(true).open(&tmp).unwrap();
        let modified = file.metadata().unwrap().modified().unwrap();
        std::io::Write::write_all(&mut file, b"changed").unwrap();
        file.set_modified(modified).unwrap();
        assert_eq!(bald_input_cache_io::stat_path(&tmp).unwrap().1, expected);
        assert!(!rollback.put_back(par));
        assert!(tmp.exists() && !app.exists());
    }

    #[test]
    fn a_failed_link_takes_back_what_it_restored() {
        let dir = tempfile::tempdir().unwrap();
        let at = |name: &str| dir.path().join(name);
        let rollback = Rollback::default();
        let put = |name: &str| rollback.restoring(&at(name), || std::fs::write(at(name), b"kept").is_ok());
        assert!(put("app.exe") && put("app.pdb") && !rollback.restoring(&at("none"), || false));
        rollback.keep_restored();
        rollback.remove_restored(&at("app.exe"));
        assert!(!at("app.exe").exists() && !at("app.pdb").exists());
        // Done once: a file there later is not Bald's.
        std::fs::write(at("app.exe"), b"new").unwrap();
        rollback.remove_restored(&at("app.exe"));
        assert!(at("app.exe").exists());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn rename_preserves_non_utf8_paths_and_rejects_embedded_nuls() {
        use std::os::unix::ffi::OsStrExt as _;
        let dir = tempfile::tempdir().unwrap();
        let from = dir.path().join(std::ffi::OsStr::from_bytes(b"app\xff"));
        let to = dir.path().join("out");
        std::fs::write(&from, b"previous").unwrap();
        assert!(!super::rename_new(&from, &dir.path().join("out\0suffix")));
        assert!(!to.exists());
        assert!(super::rename_new(&from, &to));
        assert_eq!(std::fs::read(to).unwrap(), b"previous");
    }

    #[test]
    fn a_competing_destination_survives_a_failed_rename() {
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        std::fs::write(&app, b"previous").unwrap();
        std::fs::write(&tmp, b"another creator").unwrap();
        assert!(!super::rename_new(&app, &tmp));
        assert_eq!(std::fs::read(&tmp).unwrap(), b"another creator");
        assert_eq!(std::fs::read(&app).unwrap(), b"previous");
    }

    #[test]
    fn a_competing_destination_survives_a_failed_copy() {
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        std::fs::write(&app, b"previous").unwrap();
        let expected = previous_identity(&tmp).unwrap();
        std::fs::write(&tmp, b"another creator").unwrap();
        assert!(!super::copy(&app, &tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), b"another creator");
    }
}
