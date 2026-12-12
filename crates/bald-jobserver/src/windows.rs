//! Jobserver client for Windows builds, whose jobserver is a named semaphore
//! (`--jobserver-auth=NAME`): GNU make for Windows and Cargo's `jobserver`
//! crate, which hands it to rustc and so to the linker. A token is one count.
use bald_par::Mutex;
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
use std::sync::{Arc, Weak};
use std::time::Duration;
use windows_sys::Win32::Foundation::{HANDLE, WAIT_FAILED, WAIT_OBJECT_0};
use windows_sys::Win32::System::Threading::{
    CreateEventW, INFINITE, OpenSemaphoreW, ReleaseSemaphore, SEMAPHORE_MODIFY_STATE, SYNCHRONIZATION_SYNCHRONIZE,
    SetEvent, WaitForMultipleObjects, WaitForSingleObject,
};

/// winnt.h's SEMAPHORE_QUERY_STATE, which windows-sys does not define.
const SEMAPHORE_QUERY_STATE: u32 = 0x0001;

pub(super) struct Slots {
    shared: Arc<Shared>,
    helper: Option<std::thread::JoinHandle<()>>,
    /// The build had no token free as the link joined it, and runs at least
    /// as many jobs as the link may have CPUs.
    pub(super) lean: bool,
    /// The build's job limit, as the link joined it.
    pub(super) limit: usize,
}

/// A token the build just freed is left this long for the build's own
/// waiting jobs; then the link may take it.
const BUILD_FIRST: Duration = Duration::from_millis(1);

/// Free tokens go back to the build after this long unleased: longer than
/// the gaps between a link's parallel bursts, shorter than its serial phases.
const IDLE_RETURN: Duration = Duration::from_millis(2);

struct Shared {
    semaphore: OwnedHandle,
    /// An auto-reset event: wakes the helper for new demand or shutdown.
    wake: OwnedHandle,
    gate: Arc<rayon::WorkerGate>,
    state: Mutex<State>,
    /// Leave freshly freed tokens to the build's waiting jobs first.
    build_first: bool,
}

#[derive(Default)]
struct State {
    tokens: usize,
    peak: usize,
    stopped: bool,
}

impl Slots {
    pub(super) fn join_build(build_first: bool) -> Option<Self> {
        let slots = Self::start(&bald_env::jobserver_auth()?, build_first)?;
        let shared = Arc::downgrade(&slots.shared);
        let capacity = move || match shared.upgrade() {
            Some(_) if !build_first => usize::MAX,
            Some(shared) => 1 + shared.gate.tokens() + shared.queued(),
            None => 1,
        };
        bald_execution::set_worker_gate(slots.shared.gate.clone(), capacity);
        Some(slots)
    }

    fn start(name: &str, build_first: bool) -> Option<Self> {
        let wide: Vec<u16> = name.encode_utf16().chain([0]).collect();
        // SAFETY: `wide` is NUL-terminated; the call returns a new handle or null.
        let access = SEMAPHORE_QUERY_STATE | SEMAPHORE_MODIFY_STATE | SYNCHRONIZATION_SYNCHRONIZE;
        let semaphore = unsafe { OpenSemaphoreW(access, 0, wide.as_ptr()) };
        if semaphore.is_null() {
            return None;
        }
        // SAFETY: a fresh handle owned here.
        let semaphore = unsafe { OwnedHandle::from_raw_handle(semaphore) };
        // SAFETY: an unnamed auto-reset event, initially unsignaled.
        let wake = unsafe { CreateEventW(std::ptr::null(), 0, 0, std::ptr::null()) };
        if wake.is_null() {
            return None;
        }
        // SAFETY: a fresh handle owned here.
        let wake = unsafe { OwnedHandle::from_raw_handle(wake) };
        let shared = Arc::new_cyclic(|this: &Weak<Shared>| {
            let this = this.clone();
            // A worker waits for a token: take free ones now, and leave the
            // helper waiting for the rest.
            let gate = rayon::WorkerGate::new(move || {
                if let Some(shared) = this.upgrade() {
                    shared.take_available();
                    if shared.gate.wanted() > 0 {
                        shared.signal();
                    }
                }
            });
            Shared { semaphore, wake, gate: Arc::new(gate), state: Mutex::new(State::default()), build_first }
        });
        let worker = shared.clone();
        let helper = std::thread::Builder::new().name("bald-jobserver".into()).spawn(move || worker.run()).ok()?;
        Some(Self { shared, helper: Some(helper), lean: false, limit: 0 })
    }

    /// Whether the build has no token free now and runs as many jobs as
    /// the link may have CPUs: a build of fewer (`-j 1`) leaves the machine
    /// idle even with every token taken, and its links ran 8.5% slower lean.
    pub(super) fn saturated(&mut self) -> bool {
        let (free, limit) = self.shared.count();
        self.limit = limit;
        free == 0 && limit >= bald_execution::allowed_cpus()
    }

    /// Most tokens held at once.
    pub(super) fn held(&self) -> usize {
        self.shared.state.with(|state| state.peak)
    }
}

impl Drop for Slots {
    fn drop(&mut self) {
        self.shared.state.with(|state| state.stopped = true);
        self.shared.signal();
        if let Some(helper) = self.helper.take() {
            let _ = helper.join();
        }
        self.shared.gate.open();
        let tokens = self.shared.state.with(|state| std::mem::take(&mut state.tokens));
        self.shared.give_back(tokens);
    }
}

impl Shared {
    fn semaphore(&self) -> HANDLE {
        self.semaphore.as_raw_handle()
    }

    /// Take as many tokens as waiting workers want, without waiting.
    fn take_available(&self) {
        self.state.with(|state| {
            if state.stopped {
                return;
            }
            let mut taken = 0;
            // SAFETY: a live semaphore handle; a zero timeout never blocks.
            while taken < self.gate.wanted() && unsafe { WaitForSingleObject(self.semaphore(), 0) } == WAIT_OBJECT_0 {
                state.tokens += 1;
                taken += 1;
                // A free token lowers `wanted` for the next take.
                self.gate.add_tokens(1);
            }
            state.peak = state.peak.max(state.tokens);
        });
    }

    /// Tokens free in the semaphore now, read without taking them
    /// (NtQuerySemaphore: no documented call reads a semaphore's count).
    fn queued(&self) -> usize {
        self.count().0
    }

    /// Tokens free now, and the semaphore's maximum: the build's job limit
    /// (Cargo's `-j 16` makes 16).
    fn count(&self) -> (usize, usize) {
        #[repr(C)]
        struct BasicInformation {
            current: i32,
            maximum: i32,
        }
        #[link(name = "ntdll")]
        unsafe extern "system" {
            fn NtQuerySemaphore(
                handle: HANDLE,
                class: u32,
                information: *mut BasicInformation,
                length: u32,
                returned: *mut u32,
            ) -> i32;
        }
        let mut information = BasicInformation { current: 0, maximum: 0 };
        let length = std::mem::size_of::<BasicInformation>() as u32;
        // SAFETY: class 0 (SemaphoreBasicInformation) fills this record of
        // `length` bytes for a handle opened with query access.
        let status = unsafe { NtQuerySemaphore(self.semaphore(), 0, &mut information, length, std::ptr::null_mut()) };
        if status < 0 {
            return (0, 0);
        }
        let count = |value: i32| usize::try_from(value).unwrap_or(0);
        (count(information.current), count(information.maximum))
    }

    /// Return tokens that stayed unleased; how long until the next check.
    fn return_idle(&self) -> Option<Duration> {
        let idle = self.state.with(|state| match self.gate.take_idle(IDLE_RETURN) {
            Ok(count) => {
                state.tokens -= count;
                Ok(count)
            }
            // Leased tokens can come free while the helper waits.
            Err(wait) => Err((state.tokens != 0).then(|| wait.unwrap_or(IDLE_RETURN))),
        });
        match idle {
            Ok(count) => {
                self.give_back(count);
                Some(IDLE_RETURN)
            }
            Err(next) => next,
        }
    }

    fn give_back(&self, tokens: usize) {
        if let Ok(count @ 1..) = i32::try_from(tokens) {
            // SAFETY: a live semaphore handle; the build issued these counts.
            unsafe { ReleaseSemaphore(self.semaphore(), count, std::ptr::null_mut()) };
        }
    }

    fn signal(&self) {
        // SAFETY: a live event handle.
        unsafe { SetEvent(self.wake.as_raw_handle()) };
    }

    fn run(&self) {
        loop {
            if self.state.with(|state| state.stopped) {
                return;
            }
            let timeout = self.return_idle();
            let reading = self.gate.wanted() > 0;
            let handles = [self.wake.as_raw_handle(), self.semaphore()];
            let count = if reading { 2 } else { 1 };
            let timeout = timeout.map_or(INFINITE, |wait| u32::try_from(wait.as_millis().max(1)).unwrap_or(INFINITE));
            // SAFETY: `handles` holds `count` live handles.
            let woke = unsafe { WaitForMultipleObjects(count, handles.as_ptr(), 0, timeout) };
            if woke == WAIT_FAILED {
                return;
            }
            if woke == WAIT_OBJECT_0 + 1 {
                // The wait took a token that a worker's own try found absent,
                // so the build has just freed it: hand it back, and with
                // `build_first` let the build's waiting jobs have it first.
                self.give_back(1);
                if self.build_first {
                    std::thread::sleep(BUILD_FIRST);
                }
            }
            self.take_available();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Slots;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::{Duration, Instant};
    use windows_sys::Win32::Foundation::{CloseHandle, WAIT_OBJECT_0};
    use windows_sys::Win32::System::Threading::{CreateSemaphoreW, ReleaseSemaphore, WaitForSingleObject};

    fn eventually(check: impl Fn() -> bool) {
        let start = Instant::now();
        while !check() {
            assert!(start.elapsed() < Duration::from_secs(10), "timed out");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    #[test]
    fn leases_semaphore_counts_for_waiting_workers_and_returns_idle_ones() {
        let name = format!("bald_jobserver_test_{}", std::process::id());
        let wide: Vec<u16> = name.encode_utf16().chain([0]).collect();
        // SAFETY: a named semaphore holding two tokens, closed below.
        let semaphore = unsafe { CreateSemaphoreW(std::ptr::null(), 2, 64, wide.as_ptr()) };
        assert!(!semaphore.is_null());
        let slots = Slots::start(&name, true).unwrap();
        assert_eq!(slots.shared.queued(), 2);
        let gate = slots.shared.gate.clone();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).worker_gate(Some(gate)).build().unwrap();
        let (running, peak) = (AtomicUsize::new(0), AtomicUsize::new(0));
        bald_test_support_par::install(&pool, |par| {
            par.scope(|_, scope| {
                for _ in 0..64 {
                    scope.spawn(|_, _| {
                        let now = running.fetch_add(1, Ordering::SeqCst) + 1;
                        peak.fetch_max(now, Ordering::SeqCst);
                        std::thread::sleep(Duration::from_millis(2));
                        running.fetch_sub(1, Ordering::SeqCst);
                    });
                }
            })
        });
        // Worker 0 plus one worker per token.
        assert!(peak.into_inner() <= 3);
        assert_eq!(slots.held(), 2);
        // Idle tokens go back to the build.
        eventually(|| slots.shared.state.with(|state| state.tokens) == 0);
        // The helper releases the counts after dropping its lock.
        eventually(|| slots.shared.queued() == 2);
        // SAFETY: zero-timeout waits on the live semaphore.
        let free = (0..3).filter(|_| unsafe { WaitForSingleObject(semaphore, 0) } == WAIT_OBJECT_0).count();
        assert_eq!(free, 2);
        // SAFETY: return the two counts taken just above.
        unsafe { ReleaseSemaphore(semaphore, 2, std::ptr::null_mut()) };
        drop(pool);
        drop(slots);
        // SAFETY: the handle created above.
        unsafe { CloseHandle(semaphore) };
    }

    /// A build is saturated with no token free and a job limit that fills
    /// the link's CPUs; a smaller build (`-j 1`) is not, even with none free.
    #[test]
    fn saturated_builds_have_no_free_token_and_fill_the_cpus() {
        let cpus = i32::try_from(bald_execution::allowed_cpus()).unwrap();
        for (free, limit, saturated) in [(0, cpus, true), (1, cpus, false), (0, cpus - 1, cpus <= 1)] {
            let name = format!("bald_jobserver_saturated_{}_{free}_{limit}", std::process::id());
            let wide: Vec<u16> = name.encode_utf16().chain([0]).collect();
            // SAFETY: a named semaphore of `free` tokens, closed below.
            let semaphore = unsafe { CreateSemaphoreW(std::ptr::null(), free, limit.max(1), wide.as_ptr()) };
            assert!(!semaphore.is_null());
            let mut slots = Slots::start(&name, true).unwrap();
            assert_eq!(slots.saturated(), saturated, "{free} free of {limit}");
            assert_eq!(slots.limit, usize::try_from(limit.max(1)).unwrap());
            drop(slots);
            // SAFETY: the handle created above.
            unsafe { CloseHandle(semaphore) };
        }
    }

    #[test]
    fn rejects_names_that_open_no_semaphore() {
        assert!(Slots::start("bald_jobserver_test_missing_semaphore", true).is_none());
        assert!(Slots::start("3,4", true).is_none());
    }
}
