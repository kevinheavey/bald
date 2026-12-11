//! Without a jobserver, budget workers by idle CPUs: the allowed CPUs that
//! other runnable tasks leave free. `/proc/loadavg`'s fourth field counts
//! runnable tasks system-wide at the moment it is read. While workers wait
//! for a token, one of them re-reads it each millisecond. So concurrent
//! links, compilers and tests share the CPUs instead of each starting a full
//! pool, and a link widens again as they finish. A busy machine's link
//! still takes the share a scheduler gives a full pool ([`fair_share`]).
use std::fs::File;
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

const PERIOD: Duration = Duration::from_millis(1);
/// Threads of this link outside the gate's leases that may be running:
/// the sampling waiter, worker 0 and the first helper.
const OWN_UNLEASED: usize = 3;

pub(super) struct LoadSlots {
    shared: Arc<Shared>,
}

struct Shared {
    loadavg: File,
    cpus: usize,
    gate: Arc<rayon::WorkerGate>,
    /// When the budget was last sampled, in microseconds since `epoch`.
    sampled: AtomicU64,
    epoch: Instant,
}

/// Allowed CPUs that other runnable tasks leave idle, beyond this thread.
/// Earlier Bald links still releasing their memory are not competition:
/// counting them capped back-to-back links on small hosts (`bald_exiting`).
pub(super) fn idle_cpus() -> Option<usize> {
    let (others, cpus) = others()?;
    // The link's own helpers (input header reads) finished just before this
    // reading, and Linux 7.0 still counts them for about a millisecond: a
    // 4-CPU runner read 5 to 9 runnable tasks with this link's one thread,
    // and 2 a millisecond later. A reading from before they started is
    // free of them; a crowded machine raises both.
    let others = STARTED.get().copied().flatten().map_or(others, |(started, _)| others.min(started));
    let others = others.saturating_sub(bald_exiting::tearing_down().unwrap_or(0));
    Some(cpus.saturating_sub(others.max(1)))
}

/// `others()` as the link started, before it ran helper threads.
static STARTED: std::sync::OnceLock<Option<(usize, usize)>> = std::sync::OnceLock::new();

/// Take the starting load reading (`idle_cpus`).
pub(super) fn note_start() {
    STARTED.get_or_init(others);
}

/// A full pool's fair share of the machine now ([`fair_share`]), beside
/// the runnable tasks of other programs.
pub(super) fn fair_share_now() -> Option<usize> {
    let (others, cpus) = others()?;
    Some(fair_share(cpus, others.saturating_sub(bald_exiting::tearing_down().unwrap_or(0))))
}

/// Runnable tasks other than this process's own, and the CPUs this process
/// may use. This process's runnable threads (this one, helpers it started)
/// are not competition; early in a link there are few to look at.
pub(super) fn others() -> Option<(usize, usize)> {
    let cpus = bald_pool_topology::usable_cpus();
    let running = runnable(&File::open("/proc/loadavg").ok()?)?;
    Some((beside(running.saturating_sub(own_runnable()), cpus), cpus))
}

/// Of `others` runnable tasks machine-wide, those expected on this
/// process's `cpus`. A process started on part of the machine (`taskset`, a
/// container's cpuset or CPU quota) shares it with only its part of them,
/// if they spread over the machine: counting all of them, a link pinned to
/// 12 of 96 CPUs beside about 60 runnable tasks elsewhere ran on one worker
/// (w6-nogc 303 ms, against 81 ms now and Mold's 93). Tasks pinned to the
/// same CPUs are undercounted, and the link runs as wide as Mold would.
/// Unpinned, the count stands.
fn beside(others: usize, cpus: usize) -> usize {
    static ONLINE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    // SAFETY: sysconf takes no pointers.
    let online =
        *ONLINE.get_or_init(|| usize::try_from(unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) }).unwrap_or(0));
    let started = bald_pool_topology::inherited_cpus().map_or(cpus, <[usize]>::len);
    scaled(others, cpus, started, online)
}

/// `others` spread over `online` CPUs, as seen from `cpus` of them, for a
/// process started on `started`.
fn scaled(others: usize, cpus: usize, started: usize, online: usize) -> usize {
    if started >= online {
        return others;
    }
    others.saturating_mul(cpus).div_ceil(online)
}

/// Threads of this process that are runnable now. Early in a link there
/// are few. (Counting every thread instead let 96 concurrent links run
/// wider and use 9% more CPU.)
fn own_runnable() -> usize {
    let Ok(tasks) = std::fs::read_dir("/proc/self/task") else { return 1 };
    tasks
        .filter_map(|task| std::fs::read_to_string(task.ok()?.path().join("stat")).ok())
        // "tid (name) S ...": the state follows the last ')'.
        .filter(|stat| stat.rsplit_once(')').is_some_and(|(_, rest)| rest.trim_start().starts_with('R')))
        .count()
        .max(1)
}

/// Whether this thread has waited for a CPU at least a tenth as long as it
/// has run (`/proc/thread-self/schedstat`: run and run-queue wait in ns). A
/// link a few milliseconds in waits that long only on a crowded machine.
pub(super) fn contended() -> Option<bool> {
    let text = std::fs::read_to_string("/proc/thread-self/schedstat").ok()?;
    let mut fields = text.split_ascii_whitespace().map(str::parse::<u64>);
    let (run, wait) = (fields.next()?.ok()?, fields.next()?.ok()?);
    Some(wait.saturating_mul(10) > run)
}

/// The CPUs a pool of `cpus` workers gets from a scheduler that shares
/// them among runnable threads, against `others` threads of other
/// programs: `cpus` * `cpus` / (`cpus` + `others`). Mold and Wild start
/// their whole pool and get that much; a link that took only the idle CPUs
/// ran on one worker beside a busy machine's 32 runnable threads, 9-10
/// times slower than on an idle one where they were 2-4 times slower
/// (Clang debug 15.3 s against Mold's 4.3 s). Concurrent links each take
/// their share of the others: four big ones on 32 CPUs settle near 14
/// workers each rather than 32.
fn fair_share(cpus: usize, others: usize) -> usize {
    cpus.saturating_mul(cpus) / cpus.saturating_add(others).max(1)
}

/// Tasks runnable system-wide now.
fn runnable(loadavg: &File) -> Option<usize> {
    let mut text = [0u8; 128];
    let read = loadavg.read_at(&mut text, 0).ok()?;
    // "0.52 0.58 0.59 3/1280 12345": runnable/total is the fourth field.
    let field = std::str::from_utf8(&text[..read]).ok()?.split_ascii_whitespace().nth(3)?;
    field.split_once('/')?.0.parse().ok()
}

impl LoadSlots {
    pub(super) fn start() -> Option<Self> {
        let loadavg = File::open("/proc/loadavg").ok()?;
        let cpus = bald_pool_topology::usable_cpus();
        // Workers waiting for a token refresh the sampled budget: no thread
        // of its own, and no sampling while every worker is running or idle.
        let shared = Arc::new_cyclic(|this: &Weak<Shared>| {
            let this = this.clone();
            let gate = rayon::WorkerGate::polled(PERIOD, move || {
                if let Some(shared) = this.upgrade() {
                    shared.refresh();
                }
            });
            Shared { loadavg, cpus, gate: Arc::new(gate), sampled: AtomicU64::new(0), epoch: Instant::now() }
        });
        shared.gate.set_tokens(shared.budget()?);
        let capacity = Arc::downgrade(&shared);
        bald_execution::set_worker_gate(shared.gate.clone(), move || {
            capacity.upgrade().map_or(1, |shared| 1 + shared.gate.tokens())
        });
        Some(Self { shared })
    }

    pub(super) fn held(&self) -> usize {
        self.shared.gate.tokens()
    }
}

impl Drop for LoadSlots {
    fn drop(&mut self) {
        self.shared.gate.open();
    }
}

impl Shared {
    /// Tokens for workers beyond worker 0: allowed CPUs not running others,
    /// and never fewer than a full pool's fair share of a busy machine.
    fn budget(&self) -> Option<usize> {
        let running = runnable(&self.loadavg)?;
        let others = beside(running.saturating_sub(OWN_UNLEASED + self.gate.leased()), self.cpus);
        Some(self.cpus.saturating_sub(1 + others).max(fair_share(self.cpus, others).saturating_sub(1)))
    }

    /// Re-sample at most once per period, whichever waiter asks first.
    fn refresh(&self) {
        let now = u64::try_from(self.epoch.elapsed().as_micros()).unwrap_or(u64::MAX);
        let last = self.sampled.load(Ordering::Relaxed);
        let period = u64::try_from(PERIOD.as_micros()).unwrap_or(u64::MAX);
        if now.saturating_sub(last) < period
            || self.sampled.compare_exchange(last, now, Ordering::Relaxed, Ordering::Relaxed).is_err()
        {
            return;
        }
        if let Some(budget) = self.budget() {
            self.gate.set_tokens(budget);
        }
    }
}

#[test]
fn a_pinned_process_sees_its_part_of_the_machine_s_load() {
    // Unpinned: every runnable task may run on this process's CPUs.
    assert_eq!(scaled(34, 96, 96, 96), 34);
    // Confined by Bald itself to one domain of an unpinned start: unchanged.
    assert_eq!(scaled(34, 6, 96, 96), 34);
    // Pinned to 24 of 96 CPUs: a quarter, rounded up.
    assert_eq!(scaled(34, 24, 24, 96), 9);
    assert_eq!(scaled(1, 24, 24, 96), 1);
    assert_eq!(scaled(0, 24, 24, 96), 0);
}

#[test]
fn a_busy_machine_leaves_a_full_pool_its_fair_share() {
    assert_eq!(fair_share(32, 0), 32);
    assert_eq!(fair_share(32, 32), 16);
    assert_eq!(fair_share(32, 96), 8);
    // Four links of 32 CPUs, each running 14 workers: about 14 each.
    assert_eq!(fair_share(32, 3 * 14), 13);
    assert_eq!(fair_share(1, 1000), 0);
}
