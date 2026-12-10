//! Whether other programs are keeping the machine busy (Windows).
//!
//! A descheduled yield alone does not say so on Windows: a pool as wide as
//! the machine, beside the link's helpers and main thread, deschedules its
//! own idle workers. Read that way, a 48-CPU EPYC spun its idle workers for
//! most of every link, and the spinning took the cores' second hardware
//! threads from the work: Clang release linked in 0.70 s against 0.57 s.
//!
//! The machine's busy time less this process's, over windows of at least
//! 50 ms (Windows advances both only at its clock tick, about 15.6 ms), is
//! what other programs took.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// The shortest window a verdict reads: several clock ticks.
const WINDOW_NANOS: u64 = 50_000_000;

/// Start of the current window (`now_nanos`, 0 before the first sample),
/// and the machine's and this process's busy times then, in 100 ns units
/// summed over CPUs.
static WINDOW_AT: AtomicU64 = AtomicU64::new(0);
static MACHINE: AtomicU64 = AtomicU64::new(0);
static OWN: AtomicU64 = AtomicU64::new(0);
static SAMPLING: AtomicBool = AtomicBool::new(false);
/// Whether, over the last whole window, others took a quarter of the CPUs.
static BUSY: AtomicBool = AtomicBool::new(false);

#[repr(C)]
#[derive(Default)]
struct FileTime {
    low: u32,
    high: u32,
}

impl FileTime {
    fn value(&self) -> u64 {
        (u64::from(self.high) << 32) | u64::from(self.low)
    }
}

#[link(name = "kernel32")]
extern "system" {
    fn GetSystemTimes(idle: *mut FileTime, kernel: *mut FileTime, user: *mut FileTime) -> i32;
    fn GetProcessTimes(
        process: isize,
        creation: *mut FileTime,
        exit: *mut FileTime,
        kernel: *mut FileTime,
        user: *mut FileTime,
    ) -> i32;
    fn GetCurrentProcess() -> isize;
    fn GetActiveProcessorCount(group: u16) -> u32;
}

/// Every CPU the machine's busy time covers, in all processor groups.
fn machine_cpus() -> u64 {
    const ALL_PROCESSOR_GROUPS: u16 = 0xffff;
    // SAFETY: takes a group number and returns a count.
    u64::from(unsafe { GetActiveProcessorCount(ALL_PROCESSOR_GROUPS) }.max(1))
}

/// The machine's and this process's busy times, in 100 ns units.
fn sample() -> Option<(u64, u64)> {
    let [mut idle, mut kernel, mut user] = [FileTime::default(), FileTime::default(), FileTime::default()];
    // SAFETY: three writable records for this synchronous call.
    if unsafe { GetSystemTimes(&mut idle, &mut kernel, &mut user) } == 0 {
        return None;
    }
    let [mut creation, mut exit, mut own_kernel, mut own_user] =
        [FileTime::default(), FileTime::default(), FileTime::default(), FileTime::default()];
    // SAFETY: the pseudo-handle names this process; four writable records.
    if unsafe { GetProcessTimes(GetCurrentProcess(), &mut creation, &mut exit, &mut own_kernel, &mut own_user) } == 0
    {
        return None;
    }
    // The system's kernel time includes its idle time.
    let machine = (kernel.value() + user.value()).saturating_sub(idle.value());
    Some((machine, own_kernel.value() + own_user.value()))
}

/// Begin a window, unless one is under way: as a pool starts.
pub(super) fn start(now: u64) {
    if WINDOW_AT.load(Ordering::Acquire) == 0 {
        others_busy(now);
    }
}

/// Whether other programs took at least a quarter of the CPUs over the last
/// whole window, which ends and restarts here once it is long enough.
pub(super) fn others_busy(now: u64) -> bool {
    let at = WINDOW_AT.load(Ordering::Acquire);
    if at != 0 && now.saturating_sub(at) < WINDOW_NANOS || SAMPLING.swap(true, Ordering::Acquire) {
        return BUSY.load(Ordering::Relaxed);
    }
    // Re-read under the flag: another sampler may have just closed it.
    let at = WINDOW_AT.load(Ordering::Acquire);
    let sampled = if at == 0 || now.saturating_sub(at) >= WINDOW_NANOS { sample() } else { None };
    if let Some((machine, own)) = sampled {
        if at != 0 {
            let others = machine
                .saturating_sub(MACHINE.load(Ordering::Relaxed))
                .saturating_sub(own.saturating_sub(OWN.load(Ordering::Relaxed)));
            let capacity = (now - at) / 100 * machine_cpus();
            BUSY.store(others.saturating_mul(4) >= capacity, Ordering::Relaxed);
        }
        MACHINE.store(machine, Ordering::Relaxed);
        OWN.store(own, Ordering::Relaxed);
        WINDOW_AT.store(now.max(1), Ordering::Release);
    }
    SAMPLING.store(false, Ordering::Release);
    BUSY.load(Ordering::Relaxed)
}
