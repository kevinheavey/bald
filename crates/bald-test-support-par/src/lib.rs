//! Where a test starts parallel work, as a link does: a root `Par`. Only
//! tests depend on this crate, so only tests can start a root this way.

use bald_par::Par;

#[cfg(target_os = "linux")]
pub mod affinity;

/// `f` with a root `Par`, on the global pool.
#[expect(clippy::disallowed_methods, reason = "a test starts parallel work as a link does")]
pub fn par<R>(f: impl FnOnce(&Par) -> R + Send) -> R {
    Par::enter(f)
}

/// `f` on `pool`, with a root `Par` there.
#[expect(clippy::disallowed_methods, reason = "a test starts parallel work as a link does")]
pub fn install<R: Send>(pool: &rayon::ThreadPool, f: impl FnOnce(&Par) -> R + Send) -> R {
    Par::install(pool, f)
}

/// `f` on every worker of `pool`.
#[expect(clippy::disallowed_methods, reason = "a test starts parallel work as a link does")]
pub fn broadcast<R: Send>(
    pool: &rayon::ThreadPool,
    f: impl Fn(&Par, rayon::BroadcastContext<'_>) -> R + Sync,
) -> Vec<R> {
    Par::broadcast(pool, f)
}
