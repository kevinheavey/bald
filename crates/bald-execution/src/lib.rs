//! Worker limits and scoped host policy for library links.

use bald_par::{Condvar, Mutex};
use std::cell::RefCell;
use std::io;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
static NEXT_GENERATION: AtomicU64 = AtomicU64::new(1);
static PROCESS_MAXIMUM: AtomicUsize = AtomicUsize::new(0);
static EXPLICIT_WORKERS: AtomicUsize = AtomicUsize::new(0);

pub mod threads;

/// Width admission for an enclosing build's job slots: workers of pools
/// built after [`set_worker_gate`] lease the gate's tokens to take work.
static GATE: bald_par::Once<Arc<rayon::WorkerGate>> = bald_par::Once::new();
/// Workers the enclosing build could run for this link now.
static CAPACITY: bald_par::Once<Box<dyn Fn() -> usize + Send + Sync>> = bald_par::Once::new();

/// Gate every later pool's workers. Call once, before the link's pools.
/// `capacity` sizes helper threads like an explicit worker count.
pub fn set_worker_gate(gate: Arc<rayon::WorkerGate>, capacity: impl Fn() -> usize + Send + Sync + 'static) {
    let _ = GATE.set(gate);
    let _ = CAPACITY.set(Box::new(capacity));
}

/// A background helper's share of an enclosing build's job slots. Helper 0
/// always runs; another runs only while it holds a lease, so helpers use
/// slots the link's workers leave idle and widen as the build frees more.
pub struct HelperSlot {
    index: usize,
    leased: bool,
}

impl HelperSlot {
    pub fn new(index: usize) -> Self {
        Self { index, leased: false }
    }

    /// Whether this helper may work now. Waits briefly for a slot.
    pub fn acquire(&mut self) -> bool {
        match GATE.get() {
            Some(gate) if self.index > 0 && !self.leased => {
                self.leased = gate.lease_for(std::time::Duration::from_millis(1));
                self.leased
            }
            _ => true,
        }
    }

    /// Give the slot back before waiting on something else.
    pub fn release(&mut self) {
        if std::mem::take(&mut self.leased)
            && let Some(gate) = GATE.get()
        {
            gate.release_lease();
        }
    }
}

impl Drop for HelperSlot {
    fn drop(&mut self) {
        self.release();
    }
}

/// Width for scoped threads outside Rayon. Explicit worker limits also
/// apply to work such as cache recording after the link's pool exits.
pub fn parallelism() -> usize {
    parallelism_with(allowed_cpus)
}

fn parallelism_with(cpus: impl FnOnce() -> usize) -> usize {
    let available = match POOL_CAP.load(Ordering::Relaxed) {
        0 => CAPACITY.get().map_or_else(cpus, |capacity| capacity().max(1)),
        cap => cap,
    };
    match EXPLICIT_WORKERS.load(Ordering::Relaxed) {
        0 => available,
        workers => available.min(workers),
    }
}

static SIZE_TO_CAPACITY: AtomicBool = AtomicBool::new(false);
/// A fixed worker ceiling for an ungated short link (0: none).
static POOL_CAP: AtomicUsize = AtomicUsize::new(0);

/// Run this thread below normal priority, so that the scheduler runs the
/// link's critical-path threads first when both are ready: for work that
/// overlaps the critical path and may take any idle CPU. Before the link
/// waits on such work, it calls [`raise_lowered_threads`]. Windows only; a
/// no-op elsewhere.
pub fn lower_thread_priority() {
    #[cfg(windows)]
    lowered::lower();
}

/// Return every thread [`lower_thread_priority`] lowered to normal
/// priority: the link is about to wait on their work. Windows runs no
/// below-normal thread while normal ones keep every CPU busy, except for a
/// starvation boost every few seconds: beside a busy loop per CPU, Clang's
/// link waited 34 s for its GUID identity (46 s in all, 4.5 s when raised).
pub fn raise_lowered_threads() {
    #[cfg(windows)]
    lowered::raise();
}

#[cfg(windows)]
mod lowered {
    use bald_par::Mutex;
    use std::os::windows::io::{AsRawHandle as _, FromRawHandle as _, OwnedHandle};
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use windows_sys::Win32::Foundation::{DUPLICATE_SAME_ACCESS, DuplicateHandle, HANDLE};
    use windows_sys::Win32::System::Threading::{
        GetCurrentProcess, GetCurrentThread, SetThreadPriority, THREAD_PRIORITY_BELOW_NORMAL, THREAD_PRIORITY_NORMAL,
    };

    /// The threads below normal priority now: an identity (a handle value
    /// may be reused once closed) and a handle.
    static LOWERED: Mutex<Vec<(u64, OwnedHandle)>> = Mutex::new(Vec::new());
    static NEXT: AtomicU64 = AtomicU64::new(0);

    /// Withdraws its thread's entry as the thread exits.
    struct Registered(u64);

    impl Drop for Registered {
        fn drop(&mut self) {
            let id = self.0;
            LOWERED.with(|lowered| {
                // Absent once `raise` closed it.
                if let Some(index) = lowered.iter().position(|&(entry, _)| entry == id) {
                    lowered.swap_remove(index);
                }
            });
        }
    }

    thread_local! {
        static REGISTERED: std::cell::Cell<Option<Registered>> = const { std::cell::Cell::new(None) };
    }

    /// Set once the link waited on lowered work: later threads stay normal.
    static RAISED: AtomicBool = AtomicBool::new(false);

    pub(super) fn lower() {
        // Beside other programs' work, a below-normal thread may not run at
        // all, and may hold a page the link's own threads then fault on: the
        // PDB writers waited 4.9 s on the early map's starved helpers.
        if RAISED.load(Ordering::Relaxed) || rayon::others_busy() {
            return;
        }
        let mut handle: HANDLE = std::ptr::null_mut();
        // SAFETY: duplicates this thread's pseudo-handle into a real one
        // with the same access, within this process, and owns the result.
        let handle = unsafe {
            let duplicated = DuplicateHandle(
                GetCurrentProcess(),
                GetCurrentThread(),
                GetCurrentProcess(),
                &mut handle,
                0,
                0,
                DUPLICATE_SAME_ACCESS,
            );
            (duplicated != 0).then(|| OwnedHandle::from_raw_handle(handle))
        };
        // Under the lock, so that a concurrent `raise` either sees this
        // thread or runs after its priority was lowered.
        let registered = LOWERED.with(|lowered| {
            if RAISED.load(Ordering::Relaxed) {
                return None;
            }
            // SAFETY: the pseudo-handle names this thread.
            unsafe { SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_BELOW_NORMAL) };
            handle.map(|handle| {
                let id = NEXT.fetch_add(1, Ordering::Relaxed);
                lowered.push((id, handle));
                id
            })
        });
        if let Some(id) = registered {
            REGISTERED.set(Some(Registered(id)));
        }
    }

    pub(super) fn raise() {
        LOWERED.with(|lowered| {
            RAISED.store(true, Ordering::Relaxed);
            for (_, handle) in lowered.drain(..) {
                // SAFETY: a live thread handle that `lower` duplicated.
                unsafe { SetThreadPriority(handle.as_raw_handle(), THREAD_PRIORITY_NORMAL) };
            }
        });
    }
}

/// Create later pools no wider than `workers`, and size helpers to it as to
/// an explicit worker count. For a short link that read its capacity once.
pub fn cap_workers(workers: usize) {
    // The tightest of several caps (cache placement, then load) holds.
    let workers = workers.max(1);
    let _ =
        POOL_CAP.try_update(Ordering::Relaxed, Ordering::Relaxed, |cap| (cap == 0 || workers < cap).then_some(workers));
}

/// Create later pools no wider than the build's capacity at creation. For
/// short links: their pools' thread starts cost more than gating saves, and
/// they finish before capacity changes much. Longer links keep full pools,
/// whose gated workers join as capacity returns.
pub fn size_pools_to_capacity() {
    SIZE_TO_CAPACITY.store(true, Ordering::Relaxed);
}

fn gated(builder: rayon::ThreadPoolBuilder) -> rayon::ThreadPoolBuilder {
    let builder = match POOL_CAP.load(Ordering::Relaxed) {
        0 => builder,
        cap => {
            let workers = builder.get_num_threads().min(cap);
            builder.num_threads(workers)
        }
    };
    match GATE.get() {
        Some(gate) if builder.get_worker_gate().is_none() => {
            let builder = match CAPACITY.get().filter(|_| SIZE_TO_CAPACITY.load(Ordering::Relaxed)) {
                Some(capacity) => {
                    let workers = builder.get_num_threads().min(capacity().max(1));
                    builder.num_threads(workers)
                }
                None => builder,
            };
            builder.worker_gate(Some(gate.clone()))
        }
        _ => builder,
    }
}

thread_local! {
    static CURRENT: RefCell<Option<Arc<State>>> = const { RefCell::new(None) };
}

struct State {
    generation: u64,
    maximum: Option<NonZeroUsize>,
    mask: u32,
    workers: Mutex<usize>,
    stopped: Condvar,
}

/// Restores the caller's policy, then waits for all of this link's workers.
/// Declare before link resources so pools are dropped before this guard.
pub struct Scope {
    state: Arc<State>,
    previous: Option<Arc<State>>,
    not_send: std::marker::PhantomData<std::rc::Rc<()>>,
}

impl Scope {
    pub fn enter(maximum: Option<NonZeroUsize>) -> io::Result<Self> {
        let generation = NEXT_GENERATION.fetch_add(1, Ordering::Relaxed);
        assert_ne!(generation, 0, "execution generation exhausted");
        let state = Arc::new(State {
            generation,
            maximum,
            mask: creation_mask()?,
            workers: Mutex::new(0),
            stopped: Condvar::new(),
        });
        let previous = CURRENT.with(|slot| slot.replace(Some(state.clone())));
        Ok(Self { state, previous, not_send: std::marker::PhantomData })
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        CURRENT.with(|slot| slot.replace(self.previous.take()));
        self.state.stopped.wait_while(&self.state.workers, |workers| *workers != 0, |_| ());
    }
}

/// Invocation identity propagated to workers; None outside an embedded call.
pub fn generation() -> Option<u64> {
    CURRENT.with(|slot| slot.borrow().as_ref().map(|state| state.generation))
}

pub fn embedded() -> bool {
    CURRENT.with(|slot| slot.borrow().is_some())
}

/// Set the ceiling for a one-shot library child before starting any workers.
pub fn set_process_maximum(maximum: NonZeroUsize) {
    PROCESS_MAXIMUM.store(maximum.get(), Ordering::Relaxed);
}

/// Record the worker count a user asked for (`--threads=N`, `BALD_THREADS`).
/// Helper threads that run beside the workers then fit within that request.
pub fn set_explicit_workers(workers: Option<usize>) {
    EXPLICIT_WORKERS.store(workers.unwrap_or(0), Ordering::Relaxed);
}

/// The worker count a user asked for, for a compiler Bald runs to keep to.
pub fn explicit_workers() -> Option<usize> {
    Some(EXPLICIT_WORKERS.load(Ordering::Relaxed)).filter(|&count| count != 0)
}

/// Make threads ahead of a one-shot link's pool. While pricing
/// inputs the caller can work alongside all available helpers.
pub fn start_reservoir(requested: usize) {
    bald_thread_reservoir::start(reservoir_threads(requested));
}

fn reservoir_threads(requested: usize) -> usize {
    match EXPLICIT_WORKERS.load(Ordering::Relaxed) {
        0 => requested,
        count => requested.min(count - 1),
    }
}

/// How many of `requested` background helpers to start. An explicit worker
/// count bounds the whole link's CPU use, so helpers get a quarter of it, and
/// none below four workers. At `--threads=4` more helpers only contended for
/// the same page-cache lock: 16 output-preparation helpers used 7.7-11.2 CPUs
/// and linked rustc, Clang and Firefox no faster than one did. Inside a
/// build's jobserver, the build's capacity sizes them the same way (at
/// least one), and each also takes a [`HelperSlot`].
pub fn helpers(requested: usize) -> usize {
    match EXPLICIT_WORKERS.load(Ordering::Relaxed) {
        // At least one: output preparation must not stall a large link
        // that started while the build was busy; slots admit the rest.
        0 => match POOL_CAP.load(Ordering::Relaxed) {
            0 => CAPACITY
                .get()
                .map_or_else(|| unbounded_helpers(requested), |capacity| requested.min((capacity() / 4).max(1))),
            // A short link's cap: as an explicit count, none below four.
            cap => requested.min(cap / 4),
        },
        workers => requested.min(workers / 4),
    }
}

/// Windows: a quarter of the CPUs this process may run on, as an explicit
/// worker count bounds them. Confined to 16 of 48 CPUs, Blender's link
/// started eight PDB helpers beside its 16 workers; four made it 2% faster.
/// Across the whole host a quarter is 12, above every request.
#[cfg(windows)]
fn unbounded_helpers(requested: usize) -> usize {
    requested.min((allowed_cpus() / 4).max(1))
}

#[cfg(not(windows))]
fn unbounded_helpers(requested: usize) -> usize {
    requested
}

/// The current process mask, if this host has a single processor group.
#[cfg(windows)]
pub fn process_affinity() -> Option<usize> {
    use windows_sys::Win32::System::Threading::{
        GetActiveProcessorGroupCount, GetCurrentProcess, GetProcessAffinityMask,
    };
    // SAFETY: takes no arguments.
    if unsafe { GetActiveProcessorGroupCount() } != 1 {
        return None;
    }
    let (mut process, mut system) = (0usize, 0usize);
    // SAFETY: the pseudo-handle names this process and both outputs are writable.
    let ok = unsafe { GetProcessAffinityMask(GetCurrentProcess(), &mut process, &mut system) };
    (ok != 0 && process != 0).then_some(process)
}

/// Set or restore the current process's affinity. Windows rejects invalid masks.
#[cfg(windows)]
pub fn set_process_affinity(mask: usize) -> bool {
    use windows_sys::Win32::System::Threading::{GetCurrentProcess, SetProcessAffinityMask};
    // SAFETY: the pseudo-handle names this process. The mask is passed by value.
    mask != 0 && unsafe { SetProcessAffinityMask(GetCurrentProcess(), mask) != 0 }
}

/// The CPUs this process may run on. Windows: those in its affinity mask, as
/// Linux's count already is; std counts every CPU in the machine. A process
/// that may span processor groups has no one mask to count, so it keeps
/// std's count.
pub fn allowed_cpus() -> usize {
    #[cfg(windows)]
    if let Some(mask) = process_affinity() {
        return mask.count_ones() as usize;
    }
    std::thread::available_parallelism().map_or(1, usize::from)
}

fn process_maximum() -> Option<NonZeroUsize> {
    NonZeroUsize::new(PROCESS_MAXIMUM.load(Ordering::Relaxed))
}

pub fn maximum() -> Option<NonZeroUsize> {
    CURRENT.with(|slot| slot.borrow().as_ref().map_or_else(process_maximum, |state| state.maximum))
}

pub fn limit(workers: usize) -> usize {
    maximum().map_or(workers, |max| if workers == 0 { max.get() } else { workers.min(max.get()) })
}

pub fn mask() -> Option<u32> {
    CURRENT.with(|slot| slot.borrow().as_ref().map(|state| state.mask))
}

/// Propagate the scope to dedicated workers; never register the host thread
/// in Rayon. A ticket also makes pool teardown observable at call completion.
pub fn builder(builder: rayon::ThreadPoolBuilder) -> rayon::ThreadPoolBuilder {
    gated(capped_builder(builder, maximum()))
}

fn capped_builder(builder: rayon::ThreadPoolBuilder, maximum: Option<NonZeroUsize>) -> rayon::ThreadPoolBuilder {
    if let Some(maximum) = maximum {
        let workers = builder.get_num_threads();
        return builder.num_threads(workers.min(maximum.get()));
    }
    builder
}

/// Even early input probes run inside a private pool, so incidental parallel
/// iterators cannot initialize or borrow the host's global Rayon pool.
/// `operation` gets the link's root `Par`.
pub fn install<F, R>(operation: F) -> Result<R, rayon::ThreadPoolBuildError>
where
    F: FnOnce(&bald_par::Par) -> R + Send,
    R: Send,
{
    if !embedded() {
        #[expect(clippy::disallowed_methods, reason = "a root: a command-line link starts here")]
        let result = bald_par::Par::enter(operation);
        return Ok(result);
    }
    let pool = build(rayon::ThreadPoolBuilder::new().num_threads(1))?;
    #[expect(clippy::disallowed_methods, reason = "a root: an embedded library link starts on its private pool")]
    let result = bald_par::Par::install(&pool, operation);
    Ok(result)
}

/// A parallel call outside every pool (from a stage thread) starts Rayon's
/// global pool: keep it no wider than the widest of the link's pools, which
/// each pool the link builds reports here, `width` workers wide.
pub fn bound_global_pool(width: usize) {
    static WIDEST: AtomicUsize = AtomicUsize::new(0);
    rayon::set_default_num_threads(WIDEST.fetch_max(width, Ordering::Relaxed).max(width));
}

pub fn build(builder: rayon::ThreadPoolBuilder) -> Result<rayon::ThreadPool, rayon::ThreadPoolBuildError> {
    let state = CURRENT.with(|slot| slot.borrow().clone());
    let Some(state) = state else {
        let builder = gated(capped_builder(builder, process_maximum()));
        bound_global_pool(builder.get_num_threads());
        if !bald_thread_reservoir::started() {
            return builder.build();
        }
        // Workers from threads made ahead of the pool; more as Rayon would.
        return builder
            .spawn_handler(|thread| {
                if thread.stack_size().is_none() {
                    let name = thread.name().map(str::to_owned);
                    let Err(run) = bald_thread_reservoir::hand_to_pool(name.clone(), move || thread.run()) else {
                        return Ok(());
                    };
                    let host = std::thread::Builder::new();
                    let host = if let Some(name) = name { host.name(name) } else { host };
                    return host.spawn(run).map(|_| ());
                }
                let mut host = std::thread::Builder::new();
                if let Some(name) = thread.name() {
                    host = host.name(name.to_owned());
                }
                if let Some(stack) = thread.stack_size() {
                    host = host.stack_size(stack);
                }
                host.spawn(move || thread.run()).map(|_| ())
            })
            .build();
    };
    let count = limit(builder.get_num_threads());
    gated(builder.num_threads(count))
        .spawn_handler(move |thread| {
            let ticket = Ticket::new(state.clone());
            let mut host = std::thread::Builder::new();
            if let Some(name) = thread.name() {
                host = host.name(name.to_owned());
            }
            if let Some(stack) = thread.stack_size() {
                host = host.stack_size(stack);
            }
            host.spawn(move || {
                CURRENT.with(|slot| slot.replace(Some(ticket.0.clone())));
                thread.run();
                CURRENT.with(|slot| slot.replace(None));
                drop(ticket);
            })
            .map(|_| ())
        })
        .build()
}

struct Ticket(Arc<State>);
impl Ticket {
    fn new(state: Arc<State>) -> Self {
        state.workers.with(|workers| *workers += 1);
        Self(state)
    }
}
impl Drop for Ticket {
    fn drop(&mut self) {
        let stopped = &self.0.stopped;
        self.0.workers.with(|workers| {
            *workers -= 1;
            stopped.notify_all();
        });
    }
}

/// Read the calling thread's current mask without changing it, even
/// temporarily. A Linux thread can have a separate file creation mask.
#[cfg(target_os = "linux")]
pub fn linux_umask() -> Option<u32> {
    let status = std::fs::read("/proc/thread-self/status").ok()?;
    let field = status.split(|&b| b == b'\n').find_map(|line| line.strip_prefix(b"Umask:"))?;
    let value = std::str::from_utf8(field.trim_ascii()).ok()?;
    u32::from_str_radix(value, 8).ok().filter(|&mask| mask <= 0o777)
}

// Let the kernel apply umask to a private probe. Unlike umask(2), this does
// not temporarily change permissions used by unrelated host threads.
fn creation_mask() -> io::Result<u32> {
    #[cfg(target_os = "linux")]
    if let Some(mask) = linux_umask() {
        return Ok(mask);
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
        let directory = tempfile::tempdir()?;
        let file =
            std::fs::OpenOptions::new().write(true).create_new(true).mode(0o777).open(directory.path().join("mode"))?;
        Ok(!file.metadata()?.permissions().mode() & 0o777)
    }
    #[cfg(not(unix))]
    {
        Ok(0)
    }
}

#[cfg(all(test, windows))]
mod priority_tests {
    use windows_sys::Win32::System::Threading::{
        GetCurrentThread, GetThreadPriority, THREAD_PRIORITY_BELOW_NORMAL, THREAD_PRIORITY_NORMAL,
    };

    fn priority() -> i32 {
        // SAFETY: the pseudo-handle names this thread.
        unsafe { GetThreadPriority(GetCurrentThread()) }
    }

    #[test]
    fn raising_restores_lowered_threads_and_keeps_later_ones_normal() {
        let (lowered, raised) = (bald_par::Barrier::new(2), bald_par::Barrier::new(2));
        std::thread::scope(|scope| {
            let worker = scope.spawn(|| {
                super::lower_thread_priority();
                // Beside other programs' work it stays normal.
                let first = priority();
                lowered.wait();
                raised.wait();
                (first, priority())
            });
            lowered.wait();
            super::raise_lowered_threads();
            raised.wait();
            let (first, after) = worker.join().unwrap();
            assert!(first == THREAD_PRIORITY_BELOW_NORMAL || rayon::others_busy(), "{first}");
            assert_eq!(after, THREAD_PRIORITY_NORMAL);
        });
        // Once raised, later threads are not lowered.
        let later = std::thread::spawn(|| {
            super::lower_thread_priority();
            priority()
        });
        assert_eq!(later.join().unwrap(), THREAD_PRIORITY_NORMAL);
    }
}

#[cfg(test)]
mod helper_tests {
    #[test]
    fn explicit_workers_bound_helpers_and_scoped_work() {
        super::set_explicit_workers(None);
        // Windows bounds them to a quarter of the allowed CPUs.
        let unbounded = if cfg!(windows) { 16.min((super::allowed_cpus() / 4).max(1)) } else { 16 };
        assert_eq!(super::helpers(16), unbounded);
        super::set_explicit_workers(Some(1));
        assert_eq!(super::parallelism(), 1);
        assert_eq!(super::threads::width(), 1);
        assert_eq!(super::reservoir_threads(16), 0);
        super::set_explicit_workers(Some(4));
        assert_eq!(super::helpers(16), 1);
        assert_eq!(super::parallelism(), super::allowed_cpus().min(4));
        assert_eq!(super::threads::width(), super::allowed_cpus().min(4));
        assert_eq!(super::reservoir_threads(16), 3);
        super::set_explicit_workers(Some(3));
        assert_eq!(super::helpers(16), 0);
        super::set_explicit_workers(Some(96));
        assert_eq!(super::helpers(16), 16);
        assert_eq!(super::reservoir_threads(16), 16);
        super::set_explicit_workers(None);
        assert_eq!(super::parallelism(), super::allowed_cpus());
    }
}
