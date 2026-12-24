//! One link's claim on an existing output, while it checks the file and then
//! writes over it.
//!
//! A patch, or a full link reusing the file's pages, writes the inode another
//! link of the same output may have checked a moment before. That link's own
//! patch, made against bytes that changed under it, then went over the first:
//! a Mach-O image with one edit applied twice, which the relink cache called
//! up to date. Who cannot claim the file leaves it alone and writes another.
use bald_fast_relink_plan::ForeignVerdict;
use bald_input_cache_state::CacheRead;
use std::fs::File;
use std::path::Path;

/// A claim on an output, released when dropped: a mapping or a forked
/// teardown that keeps the file open does not prolong it.
#[must_use]
pub struct Claim(Option<File>);

impl Drop for Claim {
    fn drop(&mut self) {
        if let Some(file) = &self.0 {
            let _ = file.unlock();
        }
    }
}

/// Claim the output at `path` alone, before anything is read of it to patch.
/// `None` while another link has it. Without an output, or on a file system
/// without locks, there is nothing to hold.
pub fn alone(path: &Path) -> Option<Claim> {
    claim(path, File::try_lock)
}

/// Claim the output at `path` beside others that leave its bytes as they are.
pub fn shared(path: &Path) -> Option<Claim> {
    claim(path, File::try_lock_shared)
}

/// What a relink that found `verdict` needs of `output`: `None` for a full
/// link, and where another link is writing the output, or has since it was
/// proven unchanged. A patch proves the output itself once it has its claim.
pub fn for_relink(cache: CacheRead<'_>, output: &Path, verdict: &ForeignVerdict) -> Option<Claim> {
    match verdict {
        ForeignVerdict::Null(plan) => shared(output).filter(|_| {
            cache.loaded().zip(bald_output_stat::stat_output(output)).is_some_and(|(loaded, stat)| {
                bald_input_cache_io::is_loaded_output(loaded, &stat, plan.output_restored, cache.cache_path())
            })
        }),
        ForeignVerdict::Changed(_) => alone(output),
        ForeignVerdict::Full(_) => None,
    }
}

fn claim(path: &Path, lock: fn(&File) -> Result<(), std::fs::TryLockError>) -> Option<Claim> {
    // Windows' locks would keep the link's other handles from the file too.
    let regular = cfg!(unix) && std::fs::metadata(path).is_ok_and(|metadata| metadata.is_file());
    let Some(file) = regular.then(|| File::open(path).ok()).flatten() else { return Some(Claim(None)) };
    match lock(&file) {
        Ok(()) => Some(Claim(Some(file))),
        Err(std::fs::TryLockError::WouldBlock) => None,
        Err(std::fs::TryLockError::Error(_)) => Some(Claim(None)),
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::{alone, shared};

    #[test]
    fn a_claim_excludes_writers_until_it_is_dropped() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("output");
        assert!(alone(&path).is_some());
        std::fs::write(&path, b"image").unwrap();
        let held = alone(&path).unwrap();
        // As a mapping would, a duplicate keeps the open file alive.
        let duplicate = held.0.as_ref().unwrap().try_clone().unwrap();
        assert!(alone(&path).is_none());
        assert!(shared(&path).is_none());
        drop(held);
        let reading = shared(&path).unwrap();
        assert!(shared(&path).is_some());
        assert!(alone(&path).is_none());
        drop(reading);
        assert!(alone(&path).is_some());
        drop(duplicate);
    }
}
