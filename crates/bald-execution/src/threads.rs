//! CLI sidecar threads become scoped work on the current embedded executor.
//! Their stages run in order; parallel iterators still use the call's pool.
//!
//! A native stage thread is outside every pool: its parallel calls run in
//! Rayon's global pool, which [`crate::build`] keeps no wider than the
//! link's widest pool. The Mach-O link-edit writers hash pages that way,
//! beside the link's pool: as jobs in that pool instead, a ripgrep link on
//! an idle 96-CPU host took 6.7% longer (tiny links ran 10% faster).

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
        let job = if crate::embedded() {
            Job::Inline(std::panic::catch_unwind(std::panic::AssertUnwindSafe(operation)))
        } else {
            Job::Native(self.native.spawn(operation))
        };
        Join { job: Some(job) }
    }
}

/// A spawned stage: a scoped thread, or the result of running it inline.
enum Job<'scope, T> {
    Native(std::thread::ScopedJoinHandle<'scope, T>),
    Inline(std::thread::Result<T>),
}

pub struct Join<'scope, T> {
    /// Taken by `join`; `Drop` sees what was never joined.
    job: Option<Job<'scope, T>>,
}

impl<T> Join<'_, T> {
    /// Whether `join` would return without waiting.
    pub fn is_finished(&self) -> bool {
        match &self.job {
            Some(Job::Native(thread)) => thread.is_finished(),
            Some(Job::Inline(_)) | None => true,
        }
    }

    pub fn join(mut self) -> std::thread::Result<T> {
        match self.job.take().expect("unconsumed scoped job") {
            Job::Native(thread) => thread.join(),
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
