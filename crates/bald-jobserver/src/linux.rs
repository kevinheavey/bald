//! GNU jobserver client for the pipe (`R,W`) and FIFO (`fifo:PATH`) forms.
//! Reads use a private non-blocking description of the same pipe, so the
//! build's own descriptors keep their flags.
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
use std::sync::{Arc, Mutex, MutexGuard, Weak};
use std::time::Duration;

pub(super) struct Slots {
    shared: Arc<Shared>,
    helper: Option<std::thread::JoinHandle<()>>,
}

/// A token the build just freed is left this long for the build's own
/// queued jobs, whose blocked reads see it first; then the link may take it.
const BUILD_FIRST: Duration = Duration::from_millis(1);

/// Free tokens go back to the build after this long unleased: longer than
/// the gaps between a link's parallel bursts, shorter than its serial phases.
const IDLE_RETURN: Duration = Duration::from_millis(2);

struct Shared {
    reader: File,
    writer: File,
    /// eventfd: wakes the helper for new demand or shutdown.
    wake: OwnedFd,
    gate: Arc<rayon::WorkerGate>,
    state: Mutex<State>,
    /// Leave freshly freed tokens to the build's queued jobs first.
    build_first: bool,
}

#[derive(Default)]
struct State {
    /// Bytes read from the jobserver; each is written back unchanged.
    tokens: Vec<u8>,
    peak: usize,
    stopped: bool,
}

impl Slots {
    pub(super) fn join_build(build_first: bool) -> Option<Self> {
        let slots = Self::start(&bald_env::jobserver_auth()?, build_first)?;
        let shared = Arc::downgrade(&slots.shared);
        // A giant link's helpers (output preparation for gigabytes) start
        // while the build is busy; a count fixed then would hold for the
        // whole link. Each helper past the first leases a token anyway.
        let capacity = move || match shared.upgrade() {
            Some(_) if !build_first => usize::MAX,
            Some(shared) => 1 + shared.gate.tokens() + shared.queued(),
            None => 1,
        };
        bald_execution::set_worker_gate(slots.shared.gate.clone(), capacity);
        Some(slots)
    }

    fn start(auth: &str, build_first: bool) -> Option<Self> {
        let (reader, writer) = open(auth)?;
        // SAFETY: eventfd returns a new descriptor or -1.
        let wake = unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) };
        if wake < 0 {
            return None;
        }
        // SAFETY: wake is a fresh descriptor owned here.
        let wake = unsafe { OwnedFd::from_raw_fd(wake) };
        let shared = Arc::new_cyclic(|this: &Weak<Shared>| {
            let this = this.clone();
            // A worker waits for a token: take free ones now, and leave the
            // helper polling for the rest.
            let gate = rayon::WorkerGate::new(move || {
                if let Some(shared) = this.upgrade() {
                    shared.take_available();
                    if shared.gate.wanted() > 0 {
                        shared.signal();
                    }
                }
            });
            Shared { reader, writer, wake, gate: Arc::new(gate), state: Mutex::new(State::default()), build_first }
        });
        let worker = shared.clone();
        let helper = std::thread::Builder::new().name("bald-jobserver".into()).spawn(move || worker.run()).ok()?;
        Some(Self { shared, helper: Some(helper) })
    }

    #[cfg(test)]
    fn start_test(auth: &str) -> Option<Self> {
        Self::start(auth, true)
    }

    /// Most tokens held at once.
    pub(super) fn held(&self) -> usize {
        self.shared.lock().peak
    }
}

impl Drop for Slots {
    fn drop(&mut self) {
        self.shared.lock().stopped = true;
        self.shared.signal();
        if let Some(helper) = self.helper.take() {
            let _ = helper.join();
        }
        self.shared.gate.open();
        let tokens = std::mem::take(&mut self.shared.lock().tokens);
        self.shared.give_back(&tokens);
    }
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// Read as many tokens as waiting workers want, without blocking.
    fn take_available(&self) {
        let mut state = self.lock();
        if state.stopped {
            return;
        }
        let mut reader = &self.reader;
        let mut taken = 0;
        while taken < self.gate.wanted() {
            let mut token = [0];
            match reader.read(&mut token) {
                Ok(1) => {
                    state.tokens.push(token[0]);
                    taken += 1;
                    // A free token lowers `wanted` for the next read.
                    self.gate.add_tokens(1);
                }
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                _ => break,
            }
        }
        state.peak = state.peak.max(state.tokens.len());
    }

    /// Tokens waiting in the jobserver now.
    fn queued(&self) -> usize {
        let mut count: libc::c_int = 0;
        // SAFETY: FIONREAD writes a c_int and consumes nothing.
        let ok = unsafe { libc::ioctl(self.reader.as_raw_fd(), libc::FIONREAD, &mut count) } == 0;
        if ok { usize::try_from(count).unwrap_or(0) } else { 0 }
    }

    /// Return tokens that stayed unleased; how long until the next check.
    fn return_idle(&self) -> Option<Duration> {
        let mut state = self.lock();
        match self.gate.take_idle(IDLE_RETURN) {
            Ok(count) => {
                let at = state.tokens.len() - count;
                let tokens = state.tokens.split_off(at);
                drop(state);
                self.give_back(&tokens);
                Some(IDLE_RETURN)
            }
            // Leased tokens can come free while the helper sleeps.
            Err(wait) => (!state.tokens.is_empty()).then(|| wait.unwrap_or(IDLE_RETURN)),
        }
    }

    fn give_back(&self, tokens: &[u8]) {
        let mut writer = &self.writer;
        for &token in tokens {
            // The pipe has room for every token the build issued.
            while let Err(error) = writer.write_all(&[token]) {
                if error.kind() != ErrorKind::Interrupted && error.kind() != ErrorKind::WouldBlock {
                    break;
                }
                wait_for(writer.as_raw_fd(), libc::POLLOUT);
            }
        }
    }

    fn signal(&self) {
        let one = 1u64.to_ne_bytes();
        // SAFETY: writes eight bytes from a live buffer to our eventfd.
        unsafe { libc::write(self.wake.as_raw_fd(), one.as_ptr().cast(), one.len()) };
    }

    fn run(&self) {
        loop {
            if self.lock().stopped {
                return;
            }
            let timeout = self.return_idle();
            let reading = self.gate.wanted() > 0;
            let mut fds = [
                libc::pollfd { fd: self.wake.as_raw_fd(), events: libc::POLLIN, revents: 0 },
                libc::pollfd { fd: self.reader.as_raw_fd(), events: libc::POLLIN, revents: 0 },
            ];
            let count = if reading { 2 } else { 1 };
            let timeout = timeout.map_or(-1, |wait| i32::try_from(wait.as_millis().max(1)).unwrap_or(i32::MAX));
            // SAFETY: fds holds `count` initialized pollfd entries.
            if unsafe { libc::poll(fds.as_mut_ptr(), count, timeout) } < 0 {
                if std::io::Error::last_os_error().kind() == ErrorKind::Interrupted {
                    continue;
                }
                return;
            }
            let mut drained = [0u8; 8];
            // SAFETY: reads at most eight bytes into a live buffer.
            unsafe { libc::read(self.wake.as_raw_fd(), drained.as_mut_ptr().cast(), drained.len()) };
            if reading && fds[1].revents & (libc::POLLHUP | libc::POLLERR) != 0 && fds[1].revents & libc::POLLIN == 0 {
                return;
            }
            // A worker's own read found the pipe empty, so this token is new:
            // the build's queued jobs come first.
            if self.build_first && reading && fds[1].revents & libc::POLLIN != 0 {
                std::thread::sleep(BUILD_FIRST);
            }
            self.take_available();
        }
    }
}

fn wait_for(fd: RawFd, events: i16) {
    let mut pollfd = libc::pollfd { fd, events, revents: 0 };
    // SAFETY: one initialized pollfd.
    unsafe { libc::poll(&mut pollfd, 1, -1) };
}

/// Private reader and writer for the build's jobserver.
fn open(auth: &str) -> Option<(File, File)> {
    let reopen = |fd: RawFd, write: bool| {
        OpenOptions::new()
            .read(!write)
            .write(write)
            .custom_flags(libc::O_NONBLOCK | libc::O_CLOEXEC)
            .open(format!("/proc/self/fd/{fd}"))
            .ok()
    };
    if let Some(path) = auth.strip_prefix("fifo:") {
        // O_PATH lets us validate the inode before opening it. A path
        // replacement between the two opens cannot redirect the second.
        let node = OpenOptions::new().read(true).custom_flags(libc::O_PATH | libc::O_CLOEXEC).open(path).ok()?;
        if !node.metadata().ok()?.file_type().is_fifo() {
            return None;
        }
        // Open the reader first: a non-blocking FIFO writer needs one.
        let reader = reopen(node.as_raw_fd(), false)?;
        return Some((reader, reopen(node.as_raw_fd(), true)?));
    }
    let (read, write) = auth.split_once(',')?;
    let (read, write) = (read.parse::<RawFd>().ok()?, write.parse::<RawFd>().ok()?);
    // Make can advertise descriptors a recipe did not inherit. Check both
    // ends still refer to the same pipe before treating bytes as tokens.
    if pipe_id(read, libc::O_RDONLY)? != pipe_id(write, libc::O_WRONLY)? {
        return None;
    }
    Some((reopen(read, false)?, reopen(write, true)?))
}

fn pipe_id(fd: RawFd, access: i32) -> Option<(libc::dev_t, libc::ino_t)> {
    let mut stat = std::mem::MaybeUninit::uninit();
    // SAFETY: F_GETFL takes no extra argument. fstat initializes stat on success.
    unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        if flags < 0 || flags & libc::O_ACCMODE != access || libc::fstat(fd, stat.as_mut_ptr()) != 0 {
            return None;
        }
        let stat = stat.assume_init();
        (stat.st_mode & libc::S_IFMT == libc::S_IFIFO).then_some((stat.st_dev, stat.st_ino))
    }
}

#[cfg(test)]
mod tests {
    use super::Slots;
    use std::io::{Read, Write};
    use std::os::fd::AsRawFd;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::{Duration, Instant};

    fn eventually(check: impl Fn() -> bool) {
        let start = Instant::now();
        while !check() {
            assert!(start.elapsed() < Duration::from_secs(10), "timed out");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    #[test]
    fn leases_tokens_for_waiting_workers_and_returns_idle_ones() {
        let (mut read, mut write) = std::io::pipe().unwrap();
        write.write_all(b"ab").unwrap();
        for auth in
            [format!("{},{}", read.as_raw_fd(), write.as_raw_fd()), format!("fifo:/proc/self/fd/{}", read.as_raw_fd())]
        {
            let slots = Slots::start(&auth, true).unwrap();
            let gate = slots.shared.gate.clone();
            let pool = rayon::ThreadPoolBuilder::new().num_threads(4).worker_gate(Some(gate.clone())).build().unwrap();
            let (running, peak) = (AtomicUsize::new(0), AtomicUsize::new(0));
            pool.install(|| {
                rayon::scope(|scope| {
                    for _ in 0..64 {
                        scope.spawn(|_| {
                            let now = running.fetch_add(1, Ordering::SeqCst) + 1;
                            peak.fetch_max(now, Ordering::SeqCst);
                            std::thread::sleep(Duration::from_millis(2));
                            running.fetch_sub(1, Ordering::SeqCst);
                        });
                    }
                })
            });
            // Worker 0 plus one worker per token in the pipe.
            assert!(peak.into_inner() <= 3);
            assert_eq!(slots.held(), 2);
            // Idle tokens go back to the build.
            eventually(|| slots.shared.lock().tokens.is_empty());
            let mut tokens = [0; 2];
            read.read_exact(&mut tokens).unwrap();
            tokens.sort();
            assert_eq!(&tokens, b"ab");
            write.write_all(b"ab").unwrap();
            drop(pool);
            drop(slots);
        }
    }

    #[test]
    fn rejects_unusable_descriptions() {
        let (read, _) = std::io::pipe().unwrap();
        let (_, unrelated) = std::io::pipe().unwrap();
        assert!(Slots::start_test(&format!("{},{}", read.as_raw_fd(), unrelated.as_raw_fd())).is_none());
        assert!(Slots::start_test("-2,-2").is_none());
        assert!(Slots::start_test("fifo:/dev/null").is_none());
    }
}
