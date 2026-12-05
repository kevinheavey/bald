//! GNU jobserver client for the pipe (`R,W`) and FIFO (`fifo:PATH`) forms.
//! Reads use a private non-blocking description of the same pipe, so the
//! build's own descriptors keep their flags.
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
use std::sync::{Arc, Mutex, MutexGuard};

pub(super) struct Slots {
    shared: Arc<Shared>,
    helper: Option<std::thread::JoinHandle<()>>,
}

struct Shared {
    reader: File,
    writer: File,
    /// eventfd: wakes the helper for new demand or shutdown.
    wake: OwnedFd,
    gate: Arc<rayon::WorkerGate>,
    state: Mutex<State>,
}

#[derive(Default)]
struct State {
    /// Bytes read from the jobserver; each is written back unchanged.
    tokens: Vec<u8>,
    /// Tokens worth holding: the widest gated pool's workers beyond the first.
    wanted: usize,
    stopped: bool,
}

impl Slots {
    pub(super) fn join_build() -> Option<Self> {
        let slots = Self::start(&bald_env::jobserver_auth()?)?;
        let shared = slots.shared.clone();
        bald_execution::set_worker_gate(slots.shared.gate.clone(), move |workers| shared.demand(workers));
        Some(slots)
    }

    fn start(auth: &str) -> Option<Self> {
        let (reader, writer) = open(auth)?;
        // SAFETY: eventfd returns a new descriptor or -1.
        let wake = unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) };
        if wake < 0 {
            return None;
        }
        // SAFETY: wake is a fresh descriptor owned here.
        let wake = unsafe { OwnedFd::from_raw_fd(wake) };
        let gate = Arc::new(rayon::WorkerGate::new(1));
        let shared = Arc::new(Shared { reader, writer, wake, gate, state: Mutex::new(State::default()) });
        let worker = shared.clone();
        let helper = std::thread::Builder::new().name("bald-jobserver".into()).spawn(move || worker.run()).ok()?;
        Some(Self { shared, helper: Some(helper) })
    }

    pub(super) fn held(&self) -> usize {
        self.shared.lock().tokens.len()
    }
}

impl Drop for Slots {
    fn drop(&mut self) {
        let tokens = {
            let mut state = self.shared.lock();
            state.stopped = true;
            std::mem::take(&mut state.tokens)
        };
        self.shared.signal();
        if let Some(helper) = self.helper.take() {
            let _ = helper.join();
        }
        let mut writer = &self.shared.writer;
        for token in tokens {
            // The pipe has room for every token the build issued.
            while let Err(error) = writer.write_all(&[token]) {
                if error.kind() != ErrorKind::Interrupted && error.kind() != ErrorKind::WouldBlock {
                    break;
                }
                wait_for(writer.as_raw_fd(), libc::POLLOUT);
            }
        }
        self.shared.gate.set_active(usize::MAX);
    }
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// A pool of `workers` is about to start: take what tokens are free now
    /// and let the helper wait for the rest.
    fn demand(&self, workers: usize) {
        let mut state = self.lock();
        state.wanted = state.wanted.max(workers.saturating_sub(1));
        self.take_available(&mut state);
        if !state.stopped && state.tokens.len() < state.wanted {
            self.signal();
        }
    }

    fn take_available(&self, state: &mut State) {
        if state.stopped {
            return;
        }
        let before = state.tokens.len();
        let mut reader = &self.reader;
        while state.tokens.len() < state.wanted {
            let mut token = [0];
            match reader.read(&mut token) {
                Ok(1) => state.tokens.push(token[0]),
                Err(error) if error.kind() == ErrorKind::Interrupted => {}
                _ => break,
            }
        }
        if state.tokens.len() != before {
            self.gate.set_active(1 + state.tokens.len());
        }
    }

    fn signal(&self) {
        let one = 1u64.to_ne_bytes();
        // SAFETY: writes eight bytes from a live buffer to our eventfd.
        unsafe { libc::write(self.wake.as_raw_fd(), one.as_ptr().cast(), one.len()) };
    }

    fn run(&self) {
        loop {
            let reading = {
                let state = self.lock();
                if state.stopped {
                    return;
                }
                state.tokens.len() < state.wanted
            };
            let mut fds = [
                libc::pollfd { fd: self.wake.as_raw_fd(), events: libc::POLLIN, revents: 0 },
                libc::pollfd { fd: self.reader.as_raw_fd(), events: libc::POLLIN, revents: 0 },
            ];
            let count = if reading { 2 } else { 1 };
            // SAFETY: fds holds `count` initialized pollfd entries.
            if unsafe { libc::poll(fds.as_mut_ptr(), count, -1) } < 0 {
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
            let mut state = self.lock();
            self.take_available(&mut state);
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
    use std::time::{Duration, Instant};

    fn eventually(check: impl Fn() -> bool) {
        let start = Instant::now();
        while !check() {
            assert!(start.elapsed() < Duration::from_secs(10), "timed out");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    #[test]
    fn takes_tokens_as_they_appear_and_returns_them() {
        let (mut read, mut write) = std::io::pipe().unwrap();
        write.write_all(b"ab").unwrap();
        for auth in
            [format!("{},{}", read.as_raw_fd(), write.as_raw_fd()), format!("fifo:/proc/self/fd/{}", read.as_raw_fd())]
        {
            let slots = Slots::start(&auth).unwrap();
            let gate = slots.shared.gate.clone();
            assert_eq!(gate.active(), 1);
            slots.shared.demand(4);
            assert_eq!((slots.held(), gate.active()), (2, 3));
            write.write_all(b"c").unwrap();
            eventually(|| slots.held() == 3);
            assert_eq!(gate.active(), 4);
            // No more than the widest pool's extra workers.
            write.write_all(b"d").unwrap();
            std::thread::sleep(Duration::from_millis(20));
            assert_eq!(slots.held(), 3);
            drop(slots);
            assert_eq!(gate.active(), usize::MAX);
            let mut tokens = [0; 4];
            read.read_exact(&mut tokens).unwrap();
            tokens.sort();
            assert_eq!(&tokens, b"abcd");
            write.write_all(b"ab").unwrap();
        }
    }

    #[test]
    fn rejects_unusable_descriptions() {
        let (read, _) = std::io::pipe().unwrap();
        let (_, unrelated) = std::io::pipe().unwrap();
        assert!(Slots::start(&format!("{},{}", read.as_raw_fd(), unrelated.as_raw_fd())).is_none());
        assert!(Slots::start("-2,-2").is_none());
        assert!(Slots::start("fifo:/dev/null").is_none());
    }
}
