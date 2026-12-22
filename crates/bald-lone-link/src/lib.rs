//! Whether a link is the user's only one on a hybrid Mac, and the workers it
//! then starts with.
//!
//! A link alone on the machine gains from efficiency cores while it loads its
//! inputs. Links side by side do not: each one's extra workers take time from
//! the others' performance cores. macOS has no cheap count of runnable
//! threads, so links tell each other apart by a lock on one file in the
//! user's temporary directory. Its holder is the lone link; the kernel
//! releases the lock with the process, however it ends.
use std::fs::File;
use std::path::Path;

/// The lone link's hold on the lock. Drop it once the link is done.
pub struct Lone {
    /// Workers to start with.
    pub workers: usize,
    _lock: File,
}

/// Claim the lone link's width; `None` beside another link, and on hosts
/// other than hybrid Macs.
pub fn claim() -> Option<Lone> {
    #[cfg(target_os = "macos")]
    {
        let performance = bald_macos_perflevels::performance_cores()?;
        let cores = std::thread::available_parallelism().ok()?.get();
        let workers = lone_workers(performance, cores)?;
        Some(Lone { workers, _lock: lock(&std::env::temp_dir().join("bald-link.lock"))? })
    }
    #[cfg(not(target_os = "macos"))]
    {
        None
    }
}

/// The pool of a Mach-O link whose width needs no pricing of its inputs:
/// `requested` or the environment's workers, or else `lone`'s.
pub fn pool(
    environment: bald_env::WorkerConfig,
    requested: Option<usize>,
    one_shot: bool,
    lone: Option<&Lone>,
) -> Result<rayon::ThreadPool, rayon::ThreadPoolBuildError> {
    let requested = requested.or(lone.map(|lone| lone.workers));
    if one_shot && bald_pool::threads(environment, requested) == 1 {
        bald_pool::build_for_link(rayon::ThreadPoolBuilder::new().num_threads(1), true, None)
    } else {
        bald_pool::build(environment, requested)
    }
}

/// As many efficiency cores as performance cores, with one core left for the
/// threads outside the pool. On an M4 (4+6 cores) 8 workers linked 11
/// programs 4.4% faster than 4 did, 9 workers 3.8% and 10 workers 1.7%.
#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
fn lone_workers(performance: usize, cores: usize) -> Option<usize> {
    let workers = (2 * performance).min(cores.saturating_sub(1));
    (workers > performance).then_some(workers)
}

#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
fn lock(path: &Path) -> Option<File> {
    let file = File::options().create(true).truncate(false).write(true).open(path).ok()?;
    file.try_lock().ok()?;
    Some(file)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_link_at_a_time_holds_the_lock() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("lock");
        let held = lock(&path).unwrap();
        assert!(lock(&path).is_none());
        drop(held);
        assert!(lock(&path).is_some());
        assert!(lock(&directory.path().join("absent/lock")).is_none());
    }

    #[test]
    fn widths_leave_a_core_and_never_narrow() {
        assert_eq!(lone_workers(4, 10), Some(8));
        assert_eq!(lone_workers(4, 8), Some(7));
        assert_eq!(lone_workers(8, 10), Some(9));
        // Confined to its performance cores, or to fewer.
        assert_eq!(lone_workers(4, 4), None);
        assert_eq!(lone_workers(4, 1), None);
    }
}
