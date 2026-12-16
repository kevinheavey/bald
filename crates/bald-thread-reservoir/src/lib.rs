//! Threads made ahead of a one-shot link's first worker pool.
//!
//! A link's startup is serial: it prices every input (a `stat` each, ~0.8 ms
//! for ruff's 348) and then builds its pool, one thread creation after
//! another (~0.5 ms for twelve). [`start`] has a spawner thread create
//! parked threads while the main thread goes on; [`run_parts`] lends idle
//! ones to a short parallel task such as pricing, and [`hand_to_pool`] gives
//! one to a pool as a worker, so building the pool creates no thread.
//!
//! Parked threads are never runnable. (Helpers that exit after a short task
//! are counted as runnable for about a millisecond, which the link's worker
//! budget reads.) A thread lent to a task returns to the reservoir; one
//! given to a pool exits with the pool, as a thread the pool made would.

use bald_par::{Condvar, Mutex};
use std::panic::AssertUnwindSafe;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// A parked thread's next job; it returns whether the thread stays.
type Job = Box<dyn FnOnce() -> bool + Send + 'static>;

#[derive(Default)]
struct Slot {
    job: Mutex<Option<Job>>,
    ready: Condvar,
}

/// The parked threads, each waiting on its own slot.
static IDLE: Mutex<Vec<Arc<Slot>>> = Mutex::new(Vec::new());
static STARTED: AtomicBool = AtomicBool::new(false);

/// Have a spawner thread create `count` parked threads, itself included.
/// Only the first call does anything. A one-shot process only: the threads
/// live until the process exits.
pub fn start(count: usize) {
    if count == 0 || STARTED.swap(true, Ordering::Relaxed) {
        return;
    }
    let _ = std::thread::Builder::new().spawn(move || {
        for _ in 1..count {
            let slot = Arc::new(Slot::default());
            if std::thread::Builder::new().spawn(move || serve(&slot)).is_err() {
                break;
            }
        }
        serve(&Arc::new(Slot::default()));
    });
}

/// Whether [`start`] was called: later work may wait for its threads.
pub fn started() -> bool {
    STARTED.load(Ordering::Relaxed)
}

fn serve(slot: &Arc<Slot>) {
    loop {
        IDLE.with(|idle| idle.push(slot.clone()));
        let job = slot.ready.wait_while(&slot.job, |job| job.is_none(), Option::take);
        if !job.is_some_and(|job| job()) {
            return;
        }
    }
}

fn take() -> Option<Arc<Slot>> {
    IDLE.with(Vec::pop)
}

fn give(slot: &Slot, job: Job) {
    slot.job.with(|next| *next = Some(job));
    slot.ready.notify_one();
}

/// `f`, shared with lent threads for the length of one [`run_parts`] call.
struct Parts {
    next: AtomicUsize,
    parts: usize,
    /// Erased from the caller's frame, which outlives every use: the caller
    /// waits for each lent thread to report before it returns.
    f: *const (dyn Fn(usize) + Sync),
    done: Mutex<(usize, bool)>,
    finished: Condvar,
}

// SAFETY: `f` is `Sync` and only called while the caller waits (see above).
unsafe impl Send for Parts {}
// SAFETY: as above.
unsafe impl Sync for Parts {}

impl Parts {
    fn work(&self) {
        loop {
            let part = self.next.fetch_add(1, Ordering::Relaxed);
            if part >= self.parts {
                return;
            }
            // SAFETY: the caller of `run_parts` is still waiting.
            unsafe { (*self.f)(part) };
        }
    }
}

/// Run `f(part)` for each part in `0..parts`: on the caller, and on up to
/// `helpers` idle reservoir threads, which take parts as they finish. With
/// none idle the caller runs every part. A panic in any part resumes here.
pub fn run_parts(parts: usize, helpers: usize, f: &(dyn Fn(usize) + Sync)) {
    // SAFETY: only the lifetime is erased; see `Parts::f`.
    let f: *const (dyn Fn(usize) + Sync) = unsafe { std::mem::transmute(f) };
    let shared = Arc::new(Parts {
        next: AtomicUsize::new(0),
        parts,
        f,
        done: Mutex::new((0, false)),
        finished: Condvar::new(),
    });
    let mut lent = 0;
    while lent < helpers.min(parts.saturating_sub(1)) {
        let Some(slot) = take() else { break };
        let shared = shared.clone();
        give(
            &slot,
            Box::new(move || {
                let failed = std::panic::catch_unwind(AssertUnwindSafe(|| shared.work())).is_err();
                shared.done.with(|(done, panicked)| {
                    *done += 1;
                    *panicked |= failed;
                });
                shared.finished.notify_all();
                true
            }),
        );
        lent += 1;
    }
    let own = std::panic::catch_unwind(AssertUnwindSafe(|| shared.work()));
    let panicked = shared.finished.wait_while(&shared.done, |(done, _)| *done < lent, |(_, panicked)| *panicked);
    if let Err(panic) = own {
        std::panic::resume_unwind(panic);
    }
    assert!(!panicked, "a reservoir thread's part panicked");
}

/// Give `run` to an idle reservoir thread as a pool worker, named `name`,
/// on the CPUs the calling thread may use now (as a thread it spawned would
/// inherit). Returns `run` back when no thread is idle. The thread exits
/// when `run` returns.
pub fn hand_to_pool<F: FnOnce() + Send + 'static>(name: Option<String>, run: F) -> Result<(), F> {
    let Some(slot) = take() else { return Err(run) };
    let placement = Placement::current();
    give(
        &slot,
        Box::new(move || {
            placement.apply(name.as_deref());
            run();
            false
        }),
    );
    Ok(())
}

#[cfg(target_os = "linux")]
struct Placement(Option<libc::cpu_set_t>);

#[cfg(target_os = "linux")]
impl Placement {
    fn current() -> Self {
        // SAFETY: an all-zero cpu_set_t is valid, and the kernel fills at
        // most the size it is given.
        let mut mask: libc::cpu_set_t = unsafe { std::mem::zeroed() };
        // SAFETY: as above.
        let read = unsafe { libc::sched_getaffinity(0, size_of::<libc::cpu_set_t>(), &mut mask) };
        Self((read == 0).then_some(mask))
    }

    fn apply(&self, name: Option<&str>) {
        if let Some(mask) = &self.0 {
            // SAFETY: a valid cpu_set_t of exactly the size given.
            unsafe { libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), mask) };
        }
        if let Some(name) = name {
            // The kernel keeps 15 bytes and a NUL.
            let mut bytes = [0u8; 16];
            for (to, from) in bytes.iter_mut().zip(name.bytes().filter(|&byte| byte != 0).take(15)) {
                *to = from;
            }
            // SAFETY: a NUL-terminated name of at most 16 bytes.
            unsafe { libc::prctl(libc::PR_SET_NAME, bytes.as_ptr()) };
        }
    }
}

#[cfg(not(target_os = "linux"))]
struct Placement;

#[cfg(not(target_os = "linux"))]
impl Placement {
    fn current() -> Self {
        Placement
    }

    fn apply(&self, _: Option<&str>) {}
}

#[cfg(test)]
mod tests;
