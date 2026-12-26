//! One link's staged outputs. Every link owns its own `Staging` (through its
//! output transaction), so links running side by side in one process never
//! see, publish or clean up each other's working files.

use bald_par::Mutex;
use std::borrow::Cow;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// Working names claimed by the links alive in this process. The directory
/// beside an output is shared by every link in the process, so a working
/// name must be unique across them: this is the one process-wide part, and
/// each `Staging` releases its claims when its last clone drops.
static CLAIMED: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

/// The outputs one link writes: the working file each is written at until
/// it is published, and whether an existing output may be overwritten in
/// place. Clones share the state; dropping the last one stops cleaning its
/// working files on interrupt and releases their names.
#[derive(Clone, Default)]
pub struct Staging(Arc<State>);

#[derive(Default)]
struct State {
    /// Final spelling to canonical working-file key, for every claimed name.
    claims: Mutex<Vec<(PathBuf, PathBuf)>>,
    /// Outputs being written, from final path to working file.
    staged: Mutex<Vec<(PathBuf, PathBuf)>>,
    /// See `Staging::reuse_in_place_only_when_unused`.
    only_when_unused: AtomicBool,
    fresh_sparse: AtomicBool,
    reservation: bald_output_reservation::Reservation,
}

/// Why an existing inode cannot safely be reused for this output.
#[derive(Debug)]
pub enum ReuseRefusal {
    FreshSparse,
    Filesystem(std::io::Error),
    OverlayFs,
    ExclusiveLease(std::io::Error),
}

impl std::fmt::Display for ReuseRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::FreshSparse => f.write_str("requires a fresh output inode"),
            Self::Filesystem(error) => write!(f, "cannot identify the output filesystem: {error}"),
            Self::OverlayFs => f.write_str("cannot safely reuse an OverlayFS output in place"),
            Self::ExclusiveLease(error) => write!(f, "exclusive output lease check failed: {error}"),
        }
    }
}

impl std::error::Error for ReuseRefusal {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Filesystem(error) | Self::ExclusiveLease(error) => Some(error),
            Self::FreshSparse | Self::OverlayFs => None,
        }
    }
}

/// Check that the output has no other opens or mappings at this instant.
/// Callers must still control its names until they finish writing.
#[cfg(target_os = "linux")]
pub fn check_unused(file: &std::fs::File) -> Result<(), ReuseRefusal> {
    // OverlayFS mappings retain a backing file rather than the
    // overlay descriptor. Its lease can succeed while the backing
    // inode is still mapped, so it cannot prove in-place reuse safe.
    let fs = nix::sys::statfs::fstatfs(file).map_err(|err| ReuseRefusal::Filesystem(err.into()))?;
    if fs.filesystem_type() == nix::sys::statfs::OVERLAYFS_SUPER_MAGIC {
        return Err(ReuseRefusal::OverlayFs);
    }
    bald_output_lease::check_exclusive(file).map_err(ReuseRefusal::ExclusiveLease)
}

impl Staging {
    /// The working file for `path` in this link: `working_path_of` this
    /// process, unless another live link in the process holds that name,
    /// then `.<name>.bald-<pid>-<n>`. One link always gets the same name.
    pub fn working_path(&self, path: &Path) -> Option<PathBuf> {
        self.0.claims.with(|claims| {
            if let Some((_, working)) = claims.iter().find(|(claimed, _)| claimed == path) {
                return Some(path.with_file_name(working.file_name()?));
            }
            let pid = std::process::id();
            // Claims identify directory entries, not the spelling of a path:
            // relative paths and symlinked parents can name the same working file.
            // Canonicalize only the parent, since the working file may not exist.
            let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
            let parent = std::fs::canonicalize(parent.unwrap_or_else(|| Path::new("."))).ok()?;
            let path_key = parent.join(path.file_name()?);
            let first = crate::working_path_of(&path_key, pid)?;
            let working = CLAIMED.with(|taken| {
                let working = if taken.contains(&first) {
                    (1u32..)
                        .filter_map(|n| crate::suffixed(&path_key, &format!(".bald-{pid}-{n}")))
                        .find(|candidate| !taken.contains(candidate))?
                } else {
                    first
                };
                taken.push(working.clone());
                Some(working)
            })?;
            claims.push((path.to_owned(), working.clone()));
            Some(path.with_file_name(working.file_name()?))
        })
    }

    /// The canonical final path established when this link claimed a working
    /// name. Output tracking can reuse it without resolving the parent again.
    pub fn claimed_path(&self, path: &Path) -> Option<PathBuf> {
        self.0.claims.with(|claims| {
            let (_, working) = claims.iter().find(|(claimed, _)| claimed == path)?;
            Some(working.with_file_name(path.file_name()?))
        })
    }

    /// Before writing `path` at `working`, a name from `working_path`: put
    /// back a previous output that an earlier holder of the name, killed
    /// outright, had moved aside, if its place is empty, and remove that
    /// holder's working file. No live link in this process holds the name;
    /// this link's own reservation of it, if any, is released with it, for a
    /// caller about to replace the working file (a fresh one takes the
    /// reservation instead: `take_reserved`).
    pub fn clear_leftovers(&self, path: &Path, working: &Path) {
        self.reservation().release(working);
        crate::clear_leftovers_of(path, working);
    }

    /// Record that `path` is being written at `working` until it is published.
    pub fn stage(&self, path: &Path, working: &Path) {
        self.0.staged.with(|staged| {
            staged.retain(|(final_path, previous)| {
                let other = final_path != path;
                if !other {
                    crate::cleanup::forget(previous);
                }
                other
            });
            crate::cleanup::remember(working);
            staged.push((path.to_owned(), working.to_owned()));
        });
    }

    pub fn unstage(&self, path: &Path) {
        self.0.staged.with(|staged| {
            staged.retain(|(final_path, working)| {
                let other = final_path != path;
                if !other {
                    crate::cleanup::forget(working);
                }
                other
            })
        });
    }

    /// [`publish`](crate::publish) a staged output. The working name, or the
    /// one returned, then holds the previous output: it stays registered, for
    /// an interrupt to delete, until [`discard`](crate::cleanup::discard).
    pub fn publish(&self, working: &Path, path: &Path) -> std::io::Result<Option<PathBuf>> {
        let previous = crate::publish(working, path);
        let _change = crate::cleanup::WorkingFileGuard::brief();
        self.unstage(path);
        if let Ok(Some(aside)) = &previous {
            crate::cleanup::remember(aside);
        }
        previous
    }

    /// The file to open for `path` now: its working file while it is staged.
    /// Steps that reopen an output by name between writing and publishing
    /// (debug indexes, binary conversion, permissions, recorded identities)
    /// go through this.
    pub fn resolve<'p>(&self, path: &'p Path) -> Cow<'p, Path> {
        match self
            .0
            .staged
            .with(|staged| staged.iter().find(|(final_path, _)| final_path == path).map(|(_, working)| working.clone()))
        {
            Some(working) => Cow::Owned(working),
            None => Cow::Borrowed(path),
        }
    }

    /// Overwrite an existing output in place only while no other process has
    /// it open or mapped; call before the output is
    /// opened. Overwriting keeps its page-cache storage, but every process
    /// with the old file mapped sees the new bytes. ETXTBSY protects only
    /// execve images; loaders and emulators map executables without it.
    pub fn reuse_in_place_only_when_unused(&self) {
        self.0.only_when_unused.store(true, Ordering::Relaxed);
    }

    /// Build the remaining outputs on fresh inodes without reserving padding.
    /// Call before preparation or opening begins, after relink refusal.
    pub fn prefer_fresh_sparse(&self) {
        self.0.fresh_sparse.store(true, Ordering::Relaxed);
    }

    pub fn prefers_fresh_sparse(&self) -> bool {
        self.0.fresh_sparse.load(Ordering::Relaxed)
    }

    /// A fresh working file allocated ahead of the output's open.
    pub fn reservation(&self) -> &bald_output_reservation::Reservation {
        &self.0.reservation
    }

    /// This link's reserved fresh file at `working`, once allocated, while it
    /// is still the file at that name. The one way a reservation is used: a
    /// fresh preparation or open takes it rather than clearing the name and
    /// creating another, which left the reserved file to take the output's
    /// writes, unlinked and never published.
    pub fn take_reserved(&self, working: &Path) -> Option<std::fs::File> {
        let file = self.0.reservation.take(working)?;
        let ours = file.metadata().ok().and_then(|metadata| crate::file_identity(&file, &metadata));
        // The name's own identity: on Windows `file_identity` reads the
        // handle, not the metadata, so path metadata cannot stand in.
        let named = crate::entry_identity(working).ok();
        (ours.is_some() && named == ours).then_some(file)
    }

    /// Whether `path` must be written itself, not staged at `working`: nothing
    /// can be renamed over a file that is mounted there (a container given one
    /// file of its host's).
    pub fn mounted(&self, path: &Path, working: &Path) -> bool {
        if !crate::is_mount_point(path) {
            return false;
        }
        drop(self.take_reserved(working));
        self.clear_leftovers(path, working);
        true
    }

    /// Whether the opened existing output `file` may be overwritten in place.
    /// A write lease is refused while any other process has the file open,
    /// and a mapping (a loaded library, its descriptor long closed) keeps it
    /// open; the lease is released at once, so it is only this probe.
    pub fn may_overwrite(&self, file: &std::fs::File) -> bool {
        self.check_overwrite(file).is_ok()
    }

    /// Last resort when the directory forbids both staging and renaming.
    #[cfg(unix)]
    pub fn may_replace(&self, file: &std::fs::File) -> bool {
        match self.check_overwrite(file) {
            Ok(()) => true,
            #[cfg(target_os = "linux")]
            Err(ReuseRefusal::OverlayFs) => bald_output_rename::text_output(file),
            // The kernel leases a file to its owner alone. GNU ld writes
            // another user's writable file here without asking.
            #[cfg(target_os = "linux")]
            Err(ReuseRefusal::ExclusiveLease(error)) => error.kind() == std::io::ErrorKind::PermissionDenied,
            Err(_) => false,
        }
    }

    /// Apply the reuse policy, retaining the reason for a patch refusal.
    pub fn check_overwrite(&self, file: &std::fs::File) -> Result<(), ReuseRefusal> {
        if self.prefers_fresh_sparse() {
            return Err(ReuseRefusal::FreshSparse);
        }
        if !self.0.only_when_unused.load(Ordering::Relaxed) {
            return Ok(());
        }
        #[cfg(target_os = "linux")]
        {
            check_unused(file)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = file;
            Err(ReuseRefusal::ExclusiveLease(std::io::ErrorKind::Unsupported.into()))
        }
    }
}

impl Drop for State {
    fn drop(&mut self) {
        for (_, working) in self.staged.get_mut().drain(..) {
            crate::cleanup::forget(&working);
        }
        let claims = std::mem::take(self.claims.get_mut());
        if !claims.is_empty() {
            CLAIMED.with(|taken| taken.retain(|name| !claims.iter().any(|(_, working)| working == name)));
        }
    }
}
