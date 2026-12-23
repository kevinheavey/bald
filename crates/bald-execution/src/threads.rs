//! CLI sidecar threads become scoped work on the current embedded executor.
//! Their stages run in order; parallel iterators still use the call's pool.
//!
//! A native stage thread is outside every pool: its parallel calls run in
//! Rayon's global pool, which [`crate::build`] keeps no wider than the
//! link's widest pool. The Mach-O link-edit writers hash pages that way,
//! beside the link's pool: as jobs in that pool instead, a ripgrep link on
//! an idle 96-CPU host took 6.7% longer (tiny links ran 10% faster).

use bald_par::Mutex;
use std::sync::Arc;

/// Width for an independent batch, including the calling thread. A
/// build gate can return an unlimited capacity when its workers lease
/// their slots separately. Keep the CPU and library ceilings too.
pub fn width() -> usize {
    if crate::embedded() {
        return 1;
    }
    let cpus = crate::allowed_cpus();
    crate::limit(crate::parallelism_with(|| cpus)).min(cpus)
}

pub struct Threads<'scope, 'env: 'scope> {
    native: &'scope std::thread::Scope<'scope, 'env>,
}

pub fn scope<'env, F, T>(operation: F) -> T
where
    F: for<'scope> FnOnce(&Threads<'scope, 'env>) -> T,
{
    std::thread::scope(|native| operation(&Threads { native }))
}

impl<'scope, 'env> Threads<'scope, 'env> {
    pub fn spawn<F, T>(&self, operation: F) -> Join<'scope, T>
    where
        F: FnOnce() -> T + Send + 'scope,
        T: Send + 'scope,
    {
        if crate::embedded() { inline(operation) } else { spawn_scoped(self.native, operation) }
    }
}

/// A value a new thread takes, or its spawner takes back when the system
/// refuses the thread (a `pids` cgroup, `RLIMIT_NPROC`, no memory for its
/// stack): std's `spawn` panics there, and its fallible one drops the closure.
struct Handoff<V>(Arc<Mutex<Option<V>>>);

impl<V> Handoff<V> {
    fn new(value: V) -> (Self, Self) {
        let shared = Arc::new(Mutex::new(Some(value)));
        (Self(shared.clone()), Self(shared))
    }

    fn take(self) -> V {
        self.0.with(Option::take).expect("only one side of a handoff takes its value")
    }
}

fn inline<'scope, T>(operation: impl FnOnce() -> T) -> Join<'scope, T> {
    Join { job: Some(Job::Inline(std::panic::catch_unwind(std::panic::AssertUnwindSafe(operation)))) }
}

/// `scope.spawn(operation)`, or `operation` run now where no thread can be
/// made: it must not wait for what the caller does next.
pub fn spawn_scoped<'scope, F, T>(scope: &'scope std::thread::Scope<'scope, '_>, operation: F) -> Join<'scope, T>
where
    F: FnOnce() -> T + Send + 'scope,
    T: Send + 'scope,
{
    let (theirs, ours) = Handoff::new(operation);
    match std::thread::Builder::new().spawn_scoped(scope, move || theirs.take()()) {
        Ok(thread) => Join { job: Some(Job::Native(thread)) },
        Err(_) => inline(ours.take()),
    }
}

/// `std::thread::spawn(operation)`, or `operation` run now where no thread
/// can be made, as [`spawn_scoped`] does.
pub fn spawn<F, T>(operation: F) -> Join<'static, T>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    spawn_with(operation, |operation| operation()).unwrap_or_else(inline)
}

/// Run `operation` on `value` on a new thread, or hand `value` back where no
/// thread can be made.
pub fn spawn_with<V, T>(value: V, operation: impl FnOnce(V) -> T + Send + 'static) -> Result<Join<'static, T>, V>
where
    V: Send + 'static,
    T: Send + 'static,
{
    let (theirs, ours) = Handoff::new(value);
    match std::thread::Builder::new().spawn(move || operation(theirs.take())) {
        Ok(thread) => Ok(Join { job: Some(Job::Detached(thread)) }),
        Err(_) => Err(ours.take()),
    }
}

/// A spawned stage: a scoped thread, or the result of running it inline.
enum Job<'scope, T> {
    Native(std::thread::ScopedJoinHandle<'scope, T>),
    Detached(std::thread::JoinHandle<T>),
    Inline(std::thread::Result<T>),
}

pub struct Join<'scope, T> {
    /// Taken by `join`; `Drop` sees what was never joined.
    job: Option<Job<'scope, T>>,
}

impl<T> Join<'_, T> {
    /// A stage that has already finished with `value`.
    pub fn finished(value: T) -> Self {
        Self { job: Some(Job::Inline(Ok(value))) }
    }

    /// Whether `join` would return without waiting.
    pub fn is_finished(&self) -> bool {
        match &self.job {
            Some(Job::Native(thread)) => thread.is_finished(),
            Some(Job::Detached(thread)) => thread.is_finished(),
            Some(Job::Inline(_)) | None => true,
        }
    }

    pub fn join(mut self) -> std::thread::Result<T> {
        match self.job.take().expect("unconsumed scoped job") {
            Job::Native(thread) => thread.join(),
            Job::Detached(thread) => thread.join(),
            Job::Inline(result) => result,
        }
    }
}

impl<T> Drop for Join<'_, T> {
    fn drop(&mut self) {
        if let Some(Job::Inline(Err(panic))) = self.job.take()
            && !std::thread::panicking()
        {
            std::panic::resume_unwind(panic);
        }
    }
}
