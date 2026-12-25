//! Code that decides when workers should go to sleep. See README.md
//! for an overview.

use crate::gate::WorkerGate;
use crate::latch::CoreLatch;
use crate::sync::{Condvar, Mutex};
use crossbeam_utils::CachePadded;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;

mod counters;
#[cfg(windows)]
mod load;
pub(crate) use self::counters::THREADS_MAX;
use self::counters::{AtomicCounters, JobsEventCounter};

/// The `Sleep` struct is embedded into each registry. It governs the waking and sleeping
/// of workers. It has callbacks that are invoked periodically at significant events,
/// such as when workers are looping and looking for work, when latches are set, or when
/// jobs are published, and it either blocks threads or wakes them in response to these
/// events. See the [`README.md`] in this module for more details.
///
/// [`README.md`] README.md
pub(super) struct Sleep {
    /// One "sleep state" per worker. Used to track if a worker is sleeping and to have
    /// them block.
    worker_sleep_states: Vec<CachePadded<WorkerSleepState>>,

    counters: AtomicCounters,

    /// External admission; worker 0 never needs a lease.
    gate: Option<Arc<WorkerGate>>,
    /// Per worker: holds a lease from `gate`.
    leased: Vec<CachePadded<AtomicBool>>,
}

/// An instance of this struct is created when a thread becomes idle.
/// It is consumed when the thread finds work, and passed by `&mut`
/// reference for operations that preserve the idle state. (In other
/// words, producing one of these structs is evidence the thread is
/// idle.) It tracks state such as how long the thread has been idle.
pub(super) struct IdleState {
    /// What is worker index of the idle thread?
    worker_index: usize,

    /// How many rounds have we been circling without sleeping?
    rounds: u32,

    /// Rounds searched past the usual ones ([`set_patient_idle_search`]).
    patient_rounds: u32,

    /// Idle in the worker's main loop, outside any job.
    main_loop: bool,

    /// Once we become sleepy, what was the sleepy counter value?
    /// Set to `INVALID_SLEEPY_COUNTER` otherwise.
    jobs_counter: JobsEventCounter,
}

/// The "sleep state" for an individual worker.
#[derive(Default)]
struct WorkerSleepState {
    /// Set to true when the worker goes to sleep; set to false when
    /// the worker is notified or when it wakes.
    is_blocked: Mutex<bool>,

    condvar: Condvar,
}

const ROUNDS_UNTIL_SLEEPY: u32 = 32;
const ROUNDS_UNTIL_SLEEPING: u32 = ROUNDS_UNTIL_SLEEPY + 1;
// Bald's explicitly wide pools have far more workers than the upstream
// response window was tuned against. At 96 workers, sleeping after 32 empty
// searches repeatedly exposes condvar wake latency between sub-millisecond
// linker phases. Keep the upstream narrow path unchanged and specialize only
// the separately dispatched wide loop below.
const WIDE_ROUNDS_UNTIL_SLEEPY: u32 = 256;
// Wasm's compact worker arenas finish the short archive bursts quickly.
// Keep idle searches bounded so those workers do not spend the saved time
// scanning one another's empty queues during serial linker phases.
const SHORT_ROUNDS_UNTIL_SLEEPY: u32 = 2;
const BACKOFF_YIELD_INTERVAL: u32 = 4;

/// Whether idle workers of narrow pools also search about as long as those
/// of wide ones before they sleep.
static PATIENT: AtomicBool = AtomicBool::new(false);
const PATIENT_ROUNDS: u32 = WIDE_ROUNDS_UNTIL_SLEEPY - ROUNDS_UNTIL_SLEEPY;

/// [`crate::set_patient_idle_search`].
pub(crate) fn set_patient_idle_search(patient: bool) {
    PATIENT.store(patient, Ordering::Relaxed);
}

/// A yield that took longer than this was descheduled: another runnable
/// task had the CPU. On an idle machine it returns in about a microsecond.
const DESCHEDULED_NANOS: u64 = 100_000;
/// How long idle workers spin instead of yielding after one was.
const CONTENDED_NANOS: u64 = 50_000_000;

/// Until when, in nanoseconds since `epoch`, the machine counts as busy.
static CONTENDED_UNTIL: AtomicU64 = AtomicU64::new(0);

fn now_nanos() -> u64 {
    static EPOCH: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    u64::try_from(EPOCH.get_or_init(std::time::Instant::now).elapsed().as_nanos()).unwrap_or(u64::MAX)
}

/// An idle worker's wait between searches. On an idle machine it yields,
/// which costs a syscall and keeps sibling hyperthreads free. Where a yield
/// was descheduled, the CPU went to another program for a whole time slice
/// while the link's next phase published work no one was there to take:
/// beside one busy loop per CPU, Firefox's link (171 ms idle) took 1.29 s.
/// There, for a while, idle workers spin instead, and it took 0.56 s.
#[inline]
fn idle_wait() {
    let now = now_nanos();
    if now < CONTENDED_UNTIL.load(Ordering::Relaxed) {
        for _ in 0..64 {
            std::hint::spin_loop();
        }
        return;
    }
    thread::yield_now();
    let after = now_nanos();
    if after.saturating_sub(now) > DESCHEDULED_NANOS && others_busy(after) {
        CONTENDED_UNTIL.store(after.saturating_add(CONTENDED_NANOS), Ordering::Relaxed);
    }
}

/// Whether a descheduled yield means other programs are busy. On Windows,
/// one alone does not (see `load`); elsewhere it is taken to.
#[cfg(windows)]
fn others_busy(now: u64) -> bool {
    load::others_busy(now)
}

#[cfg(not(windows))]
fn others_busy(_now: u64) -> bool {
    true
}

/// [`crate::others_busy`].
pub(crate) fn others_busy_now() -> bool {
    #[cfg(windows)]
    return load::others_busy(now_nanos());
    #[cfg(not(windows))]
    false
}

impl Sleep {
    pub(super) fn new(n_threads: usize, gate: Option<Arc<WorkerGate>>) -> Sleep {
        assert!(n_threads <= THREADS_MAX);
        #[cfg(windows)]
        load::start(now_nanos());
        Sleep {
            worker_sleep_states: (0..n_threads).map(|_| Default::default()).collect(),
            counters: AtomicCounters::new(),
            gate,
            leased: (0..n_threads).map(|_| CachePadded::new(AtomicBool::new(false))).collect(),
        }
    }

    #[inline]
    pub(super) fn start_looking(&self, worker_index: usize, main_loop: bool) -> IdleState {
        self.counters.add_inactive_thread();

        IdleState { worker_index, rounds: 0, patient_rounds: 0, jobs_counter: JobsEventCounter::DUMMY, main_loop }
    }

    /// Whether the worker may steal or take injected work.
    #[inline]
    pub(super) fn may_steal(&self, worker_index: usize) -> bool {
        self.gate.is_none() || worker_index == 0 || self.leased[worker_index].load(Ordering::Relaxed)
    }

    /// The gate, if this worker needs a lease it does not hold.
    pub(super) fn unleased_gate(&self, worker_index: usize) -> Option<&WorkerGate> {
        self.gate.as_deref().filter(|_| !self.may_steal(worker_index))
    }

    pub(super) fn set_leased(&self, worker_index: usize) {
        self.leased[worker_index].store(true, Ordering::Relaxed);
    }

    /// Give this worker's lease, if it holds one, back to the gate: when it
    /// blocks in sleep, and when it leaves its main loop (a pool dropped
    /// while the worker was still searching would otherwise keep it).
    pub(super) fn release_lease(&self, worker_index: usize) {
        if let Some(gate) = &self.gate {
            if worker_index != 0 && self.leased[worker_index].swap(false, Ordering::Relaxed) {
                gate.release();
            }
        }
    }

    /// Stop counting a woken, unleased worker as an idle searcher, and give
    /// the wake to worker 0 so the work it signalled is not stranded.
    pub(super) fn pause_idle(&self, worker_index: usize) {
        debug_assert_ne!(worker_index, 0);
        self.counters.sub_inactive_thread();
        self.wake_specific_thread(0);
    }

    pub(super) fn wake_worker_zero(&self) {
        self.wake_specific_thread(0);
    }

    pub(super) fn resume_idle(&self) {
        self.counters.add_inactive_thread();
    }

    #[inline]
    pub(super) fn work_found(&self) {
        // If we were the last idle thread and other threads are still sleeping,
        // then we should wake up another thread.
        let threads_to_wake = self.counters.sub_inactive_thread();
        self.wake_any_threads(threads_to_wake as u32);
    }

    #[inline]
    pub(super) fn no_work_found<const BACKOFF: bool>(
        &self,
        idle_state: &mut IdleState,
        latch: &CoreLatch,
        has_injected_jobs: impl FnOnce() -> bool,
    ) -> bool {
        if idle_state.rounds < ROUNDS_UNTIL_SLEEPY {
            if !BACKOFF || idle_state.rounds % BACKOFF_YIELD_INTERVAL == 0 {
                idle_wait();
            }
            idle_state.rounds += 1;
        } else if idle_state.rounds == ROUNDS_UNTIL_SLEEPY {
            if idle_state.patient_rounds < PATIENT_ROUNDS && PATIENT.load(Ordering::Relaxed) {
                idle_state.patient_rounds += 1;
                idle_wait();
                return false;
            }
            idle_state.jobs_counter = self.announce_sleepy();
            idle_state.rounds += 1;
            idle_wait();
        } else if idle_state.rounds < ROUNDS_UNTIL_SLEEPING {
            idle_state.rounds += 1;
            idle_wait();
        } else {
            debug_assert_eq!(idle_state.rounds, ROUNDS_UNTIL_SLEEPING);
            return self.sleep(idle_state, latch, ROUNDS_UNTIL_SLEEPY, has_injected_jobs);
        }
        false
    }

    #[inline]
    pub(super) fn no_work_found_wide<const BACKOFF: bool>(
        &self,
        idle_state: &mut IdleState,
        latch: &CoreLatch,
        has_injected_jobs: impl FnOnce() -> bool,
    ) -> bool {
        if idle_state.rounds < WIDE_ROUNDS_UNTIL_SLEEPY {
            // Empty-queue searches already use bounded CPU backoff. Yielding
            // after every such search makes scheduler work dominate short
            // linker phases; retain periodic cooperation without a syscall
            // on every round. Ordinary wide searches keep their old policy.
            if !BACKOFF || idle_state.rounds % BACKOFF_YIELD_INTERVAL == 0 {
                idle_wait();
            }
            idle_state.rounds += 1;
        } else if idle_state.rounds == WIDE_ROUNDS_UNTIL_SLEEPY {
            idle_state.jobs_counter = self.announce_sleepy();
            idle_state.rounds += 1;
            idle_wait();
        } else if idle_state.rounds < WIDE_ROUNDS_UNTIL_SLEEPY + 1 {
            idle_state.rounds += 1;
            idle_wait();
        } else {
            debug_assert_eq!(idle_state.rounds, WIDE_ROUNDS_UNTIL_SLEEPY + 1);
            return self.sleep(idle_state, latch, WIDE_ROUNDS_UNTIL_SLEEPY, has_injected_jobs);
        }
        false
    }

    #[inline]
    pub(super) fn no_work_found_short(
        &self,
        idle_state: &mut IdleState,
        latch: &CoreLatch,
        has_injected_jobs: impl FnOnce() -> bool,
    ) -> bool {
        if idle_state.rounds < SHORT_ROUNDS_UNTIL_SLEEPY {
            idle_wait();
            idle_state.rounds += 1;
        } else if idle_state.rounds == SHORT_ROUNDS_UNTIL_SLEEPY {
            idle_state.jobs_counter = self.announce_sleepy();
            idle_state.rounds += 1;
            idle_wait();
        } else if idle_state.rounds < SHORT_ROUNDS_UNTIL_SLEEPY + 1 {
            idle_state.rounds += 1;
            idle_wait();
        } else {
            debug_assert_eq!(idle_state.rounds, SHORT_ROUNDS_UNTIL_SLEEPY + 1);
            return self.sleep(idle_state, latch, SHORT_ROUNDS_UNTIL_SLEEPY, has_injected_jobs);
        }
        false
    }

    #[cold]
    fn announce_sleepy(&self) -> JobsEventCounter {
        self.counters.increment_jobs_event_counter_if(JobsEventCounter::is_active).jobs_counter()
    }

    #[cold]
    fn sleep(
        &self,
        idle_state: &mut IdleState,
        latch: &CoreLatch,
        sleepy_rounds: u32,
        has_injected_jobs: impl FnOnce() -> bool,
    ) -> bool {
        let worker_index = idle_state.worker_index;

        if !latch.get_sleepy() {
            return false;
        }

        let sleep_state = &self.worker_sleep_states[worker_index];
        let mut is_blocked = sleep_state.is_blocked.lock().unwrap();
        debug_assert!(!*is_blocked);

        // Our latch was signalled. We should wake back up fully as we
        // will have some stuff to do.
        if !latch.fall_asleep() {
            idle_state.wake_fully();
            return false;
        }

        loop {
            let counters = self.counters.load(Ordering::SeqCst);

            // Check if the JEC has changed since we got sleepy.
            debug_assert!(idle_state.jobs_counter.is_sleepy());
            if counters.jobs_counter() != idle_state.jobs_counter {
                // JEC has changed, so a new job was posted, but for some reason
                // we didn't see it. We should return to just before the SLEEPY
                // state so we can do another search and (if we fail to find
                // work) go back to sleep.
                idle_state.wake_partly(sleepy_rounds);
                latch.wake_up();
                return false;
            }

            // Otherwise, let's move from IDLE to SLEEPING.
            if self.counters.try_add_sleeping_thread(counters) {
                break;
            }
        }

        // Successfully registered as asleep.

        // We have one last check for injected jobs to do. This protects against
        // deadlock in the very unlikely event that
        //
        // - an external job is being injected while we are sleepy
        // - that job triggers the rollover over the JEC such that we don't see it
        // - we are the last active worker thread
        std::sync::atomic::fence(Ordering::SeqCst);
        if has_injected_jobs() {
            // If we see an externally injected job, then we have to 'wake
            // ourselves up'. (Ordinarily, `sub_sleeping_thread` is invoked by
            // the one that wakes us.)
            self.counters.sub_sleeping_thread();
        } else {
            // If we don't see an injected job (the normal case), then flag
            // ourselves as asleep and wait till we are notified.
            //
            // (Note that `is_blocked` is held under a mutex and the mutex was
            // acquired *before* we incremented the "sleepy counter". This means
            // that whomever is coming to wake us will have to wait until we
            // release the mutex in the call to `wait`, so they will see this
            // boolean as true.)
            // A sleeping worker gives its lease back to the gate.
            self.release_lease(worker_index);
            *is_blocked = true;
            while *is_blocked {
                is_blocked = sleep_state.condvar.wait(is_blocked).unwrap();
            }
        }

        // Update other state:
        idle_state.wake_fully();
        latch.wake_up();
        true
    }

    /// Notify the given thread that it should wake up (if it is
    /// sleeping).  When this method is invoked, we typically know the
    /// thread is asleep, though in rare cases it could have been
    /// awoken by (e.g.) new work having been posted.
    pub(super) fn notify_worker_latch_is_set(&self, target_worker_index: usize) {
        self.wake_specific_thread(target_worker_index);
    }

    /// Signals that `num_jobs` new jobs were injected into the thread
    /// pool from outside. This function will ensure that there are
    /// threads available to process them, waking threads from sleep
    /// if necessary.
    ///
    /// # Parameters
    ///
    /// - `num_jobs` -- lower bound on number of jobs available for stealing.
    ///   We'll try to get at least one thread per job.
    #[inline]
    pub(super) fn new_injected_jobs(&self, num_jobs: u32, queue_was_empty: bool) {
        // This fence is needed to guarantee that threads
        // as they are about to fall asleep, observe any
        // new jobs that may have been injected.
        std::sync::atomic::fence(Ordering::SeqCst);

        self.new_jobs(num_jobs, queue_was_empty)
    }

    /// Signals that `num_jobs` new jobs were pushed onto a thread's
    /// local deque. This function will try to ensure that there are
    /// threads available to process them, waking threads from sleep
    /// if necessary. However, this is not guaranteed: under certain
    /// race conditions, the function may fail to wake any new
    /// threads; in that case the existing thread should eventually
    /// pop the job.
    ///
    /// # Parameters
    ///
    /// - `num_jobs` -- lower bound on number of jobs available for stealing.
    ///   We'll try to get at least one thread per job.
    #[inline]
    pub(super) fn new_internal_jobs(&self, num_jobs: u32, queue_was_empty: bool) {
        self.new_jobs(num_jobs, queue_was_empty)
    }

    /// Common helper for `new_injected_jobs` and `new_internal_jobs`.
    #[inline]
    fn new_jobs(&self, num_jobs: u32, queue_was_empty: bool) {
        // Read the counters and -- if sleepy workers have announced themselves
        // -- announce that there is now work available. The final value of `counters`
        // with which we exit the loop thus corresponds to a state when
        let counters = self.counters.increment_jobs_event_counter_if(JobsEventCounter::is_sleepy);
        let num_awake_but_idle = counters.awake_but_idle_threads();
        let num_sleepers = counters.sleeping_threads();

        if num_sleepers == 0 {
            // nobody to wake
            return;
        }

        // Promote from u16 to u32 so we can interoperate with
        // num_jobs more easily.
        let num_awake_but_idle = num_awake_but_idle as u32;
        let num_sleepers = num_sleepers as u32;

        // If the queue is non-empty, then we always wake up a worker
        // -- clearly the existing idle jobs aren't enough. Otherwise,
        // check to see if we have enough idle workers.
        if !queue_was_empty {
            let num_to_wake = Ord::min(num_jobs, num_sleepers);
            self.wake_any_threads(num_to_wake);
        } else if num_awake_but_idle < num_jobs {
            let num_to_wake = Ord::min(num_jobs - num_awake_but_idle, num_sleepers);
            self.wake_any_threads(num_to_wake);
        }
    }

    #[cold]
    fn wake_any_threads(&self, mut num_to_wake: u32) {
        if num_to_wake > 0 {
            for i in 0..self.worker_sleep_states.len() {
                if self.wake_specific_thread(i) {
                    num_to_wake -= 1;
                    if num_to_wake == 0 {
                        return;
                    }
                }
            }
        }
    }

    fn wake_specific_thread(&self, index: usize) -> bool {
        let sleep_state = &self.worker_sleep_states[index];

        let mut is_blocked = sleep_state.is_blocked.lock().unwrap();
        if *is_blocked {
            *is_blocked = false;

            // When the thread went to sleep, it will have incremented
            // this value. When we wake it, its our job to decrement
            // it. We could have the thread do it, but that would
            // introduce a delay between when the thread was
            // *notified* and when this counter was decremented. That
            // might mislead people with new work into thinking that
            // there are sleeping threads that they should try to
            // wake, when in fact there is nothing left for them to
            // do. Decrement before releasing the lock: the worker can
            // then wake at once, even without the notification, and
            // leave the inactive count, which must not drop below this.
            self.counters.sub_sleeping_thread();

            // Notified while this held the lock, the worker would wake only
            // to block on it.
            drop(is_blocked);
            sleep_state.condvar.notify_one();

            true
        } else {
            false
        }
    }
}

impl IdleState {
    pub(super) fn is_main_loop(&self) -> bool {
        self.main_loop
    }

    fn wake_fully(&mut self) {
        self.rounds = 0;
        self.patient_rounds = 0;
        self.jobs_counter = JobsEventCounter::DUMMY;
    }

    fn wake_partly(&mut self, sleepy_rounds: u32) {
        // Re-enter this policy's announcement step. Resetting the four-round
        // path to 32 skips it and repeatedly compares a dummy jobs counter.
        self.rounds = sleepy_rounds;
        self.jobs_counter = JobsEventCounter::DUMMY;
    }
}

#[cfg(test)]
mod rearm_tests {
    use super::*;
    use crate::latch::{AsCoreLatch, OnceLatch};

    fn partial_wake_refreshes_counter<const BACKOFF: bool>(rounds: u32) {
        let sleep = Sleep::new(1, None);
        let owner = OnceLatch::new();
        let latch = owner.as_core_latch();
        let mut idle = sleep.start_looking(0, false);
        let step = |idle: &mut IdleState| match rounds {
            SHORT_ROUNDS_UNTIL_SLEEPY => sleep.no_work_found_short(idle, latch, || false),
            ROUNDS_UNTIL_SLEEPY => sleep.no_work_found::<BACKOFF>(idle, latch, || false),
            WIDE_ROUNDS_UNTIL_SLEEPY => sleep.no_work_found_wide::<BACKOFF>(idle, latch, || false),
            _ => unreachable!(),
        };
        for _ in 0..=rounds {
            step(&mut idle);
        }
        assert_eq!(idle.rounds, rounds + 1);
        assert!(idle.jobs_counter.is_sleepy());
        let old_counter = idle.jobs_counter;
        // Model a job publication after announcing sleepiness, before the
        // worker registers as asleep. It must search and announce again.
        sleep.new_internal_jobs(1, false);
        assert_ne!(old_counter, sleep.counters.load(Ordering::SeqCst).jobs_counter());
        step(&mut idle);
        assert_eq!(idle.rounds, rounds);
        step(&mut idle);
        assert_eq!(idle.rounds, rounds + 1);
        assert!(idle.jobs_counter.is_sleepy());
        assert_eq!(idle.jobs_counter, sleep.counters.load(Ordering::SeqCst).jobs_counter());
        sleep.work_found();
    }

    #[test]
    fn short_partial_wake_rearms_sleep_announcement() {
        partial_wake_refreshes_counter::<false>(SHORT_ROUNDS_UNTIL_SLEEPY);
    }
    #[test]
    fn normal_partial_wake_rearms_sleep_announcement() {
        partial_wake_refreshes_counter::<false>(ROUNDS_UNTIL_SLEEPY);
    }
    #[test]
    fn wide_partial_wake_rearms_sleep_announcement() {
        partial_wake_refreshes_counter::<false>(WIDE_ROUNDS_UNTIL_SLEEPY);
    }
    #[test]
    fn backoff_partial_wake_rearms_sleep_announcement() {
        partial_wake_refreshes_counter::<true>(ROUNDS_UNTIL_SLEEPY);
        partial_wake_refreshes_counter::<true>(WIDE_ROUNDS_UNTIL_SLEEPY);
    }

    /// A woken worker leaves the inactive count at once. The waker must have
    /// dropped it from the sleeping count by then, which `Counters` asserts.
    #[test]
    fn woken_workers_leave_the_sleeping_count_first() {
        let pool = crate::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        for round in 0..5_000u64 {
            pool.scope(|scope| {
                for _ in 0..3 {
                    scope.spawn(|_| {});
                }
            });
            if round % 4 == 0 {
                std::thread::sleep(std::time::Duration::from_micros(round % 200));
            }
        }
    }
}
