//! GNU jobserver client for the pipe (`R,W`) and FIFO (`fifo:PATH`) forms.
//! Reads use a private non-blocking description of the same pipe, so the
//! build's own descriptors keep their flags: Linux reopens either form
//! through `/proc/self/fd`, macOS opens a FIFO by its path.
//!
//! A macOS pipe (Cargo's form) has no private description: `/dev/fd/N` dups
//! the build's, and setting `O_NONBLOCK` on that would make the reads of
//! macOS's GNU Make 3.81 fail. There only the helper thread reads, outside
//! the state lock, once `FIONREAD` shows a token. If another process takes
//! it first, the read blocks until the next one; shutdown interrupts it with
//! `SIGUSR1`, as Cargo's own jobserver client does.
#![cfg(any(target_os = "linux", target_os = "macos"))]

use bald_par::Mutex;
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
use std::sync::{Arc, Weak};
use std::time::Duration;

pub struct Slots {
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
    /// Wakes the helper for new demand or shutdown.
    wake: Wake,
    gate: Arc<rayon::WorkerGate>,
    state: Mutex<State>,
    /// Leave freshly freed tokens to the build's queued jobs first.
    build_first: bool,
    /// `reader` is the build's own blocking description: only the helper
    /// reads it (macOS pipes).
    blocking: bool,
}

#[derive(Default)]
struct State {
    /// Bytes read from the jobserver; each is written back unchanged.
    tokens: Vec<u8>,
    peak: usize,
    stopped: bool,
}

impl Slots {
    pub fn join_build(build_first: bool) -> Option<Self> {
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
        let (reader, writer, blocking) = open(auth)?;
        #[cfg(target_os = "macos")]
        if blocking && !interrupt::install() {
            return None;
        }
        let wake = Wake::new()?;
        let shared = Arc::new_cyclic(|this: &Weak<Shared>| {
            let this = this.clone();
            // A worker waits for a token: take free ones now, and leave the
            // helper polling for the rest.
            let gate = rayon::WorkerGate::new(move || {
                if let Some(shared) = this.upgrade() {
                    if !shared.blocking {
                        shared.take_available();
                    }
                    // Even if the worker met all demand itself, the helper must
                    // start checking when the acquired tokens can go back.
                    shared.signal();
                }
            });
            let state = Mutex::new(State::default());
            Shared { reader, writer, wake, gate: Arc::new(gate), state, build_first, blocking }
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
    pub fn held(&self) -> usize {
        self.shared.state.with(|state| state.peak)
    }
}

impl Drop for Slots {
    fn drop(&mut self) {
        self.shared.state.with(|state| state.stopped = true);
        self.shared.signal();
        if let Some(helper) = self.helper.take() {
            #[cfg(target_os = "macos")]
            if self.shared.blocking {
                interrupt::until_finished(&helper);
            }
            let _ = helper.join();
        }
        self.shared.gate.open();
        let tokens = self.shared.state.with(|state| std::mem::take(&mut state.tokens));
        self.shared.give_back(&tokens);
    }
}

impl Shared {
    /// Read as many tokens as waiting workers want, without blocking.
    fn take_available(&self) {
        self.state.with(|state| {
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
        });
    }

    /// The helper's reads from a blocking description: one token at a time
    /// while workers want them and the pipe shows one, without the state
    /// lock, so shutdown can stop a read that lost its token to another
    /// process. Interrupted reads end the round.
    fn take_queued(&self) {
        while self.gate.wanted() > 0 && self.queued() > 0 && !self.state.with(|state| state.stopped) {
            let mut token = [0];
            if !matches!((&self.reader).read(&mut token), Ok(1)) {
                return;
            }
            self.state.with(|state| {
                state.tokens.push(token[0]);
                state.peak = state.peak.max(state.tokens.len());
            });
            self.gate.add_tokens(1);
        }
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
        let idle = self.state.with(|state| match self.gate.take_idle(IDLE_RETURN) {
            Ok(count) => {
                let at = state.tokens.len() - count;
                Ok(state.tokens.split_off(at))
            }
            // Leased tokens can come free while the helper sleeps.
            Err(wait) => Err((!state.tokens.is_empty()).then(|| wait.unwrap_or(IDLE_RETURN))),
        });
        match idle {
            Ok(tokens) => {
                self.give_back(&tokens);
                Some(IDLE_RETURN)
            }
            Err(next) => next,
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
                wait_for_writable(writer.as_raw_fd());
            }
        }
    }

    fn signal(&self) {
        self.wake.signal();
    }

    fn run(&self) {
        loop {
            if self.state.with(|state| state.stopped) {
                return;
            }
            // Workers cannot read a blocking description: take the tokens
            // already waiting for them, as their own reads would.
            if self.blocking {
                self.take_queued();
            }
            let timeout = self.return_idle();
            let reading = self.gate.wanted() > 0;
            let mut fds = [
                libc::pollfd { fd: self.wake.fd(), events: libc::POLLIN, revents: 0 },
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
            self.wake.drain();
            if reading && fds[1].revents & (libc::POLLHUP | libc::POLLERR) != 0 && fds[1].revents & libc::POLLIN == 0 {
                return;
            }
            // A worker's own read found the pipe empty, so this token is new:
            // the build's queued jobs come first.
            if self.build_first && reading && fds[1].revents & libc::POLLIN != 0 {
                std::thread::sleep(BUILD_FIRST);
            }
            if self.blocking {
                self.take_queued();
            } else {
                self.take_available();
            }
        }
    }
}

/// Wakes the helper thread: an eventfd on Linux, a non-blocking pipe on macOS.
struct Wake {
    read: OwnedFd,
    #[cfg(target_os = "macos")]
    write: OwnedFd,
}

impl Wake {
    #[cfg(target_os = "linux")]
    fn new() -> Option<Self> {
        // SAFETY: eventfd returns a new descriptor or -1.
        let fd = unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) };
        // SAFETY: fd is a fresh descriptor owned here.
        (fd >= 0).then(|| Self { read: unsafe { OwnedFd::from_raw_fd(fd) } })
    }

    #[cfg(target_os = "macos")]
    fn new() -> Option<Self> {
        let mut fds = [0; 2];
        // SAFETY: pipe writes two descriptors into a live array on success.
        if unsafe { libc::pipe(fds.as_mut_ptr()) } != 0 {
            return None;
        }
        // SAFETY: both are fresh descriptors owned here.
        let (read, write) = unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) };
        for fd in [&read, &write] {
            // SAFETY: F_SETFD and F_SETFL take an int flag argument.
            unsafe {
                libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC);
                libc::fcntl(fd.as_raw_fd(), libc::F_SETFL, libc::O_NONBLOCK);
            }
        }
        Some(Self { read, write })
    }

    fn fd(&self) -> RawFd {
        self.read.as_raw_fd()
    }

    fn signal(&self) {
        let one = 1u64.to_ne_bytes();
        #[cfg(target_os = "linux")]
        let (fd, len) = (self.read.as_raw_fd(), one.len());
        // A full pipe already holds a wake.
        #[cfg(target_os = "macos")]
        let (fd, len) = (self.write.as_raw_fd(), 1);
        // SAFETY: writes at most eight bytes from a live buffer.
        unsafe { libc::write(fd, one.as_ptr().cast(), len) };
    }

    fn drain(&self) {
        let mut drained = [0u8; 64];
        // SAFETY: reads at most 64 bytes into a live buffer; the eventfd
        // takes the first eight.
        unsafe { libc::read(self.read.as_raw_fd(), drained.as_mut_ptr().cast(), drained.len()) };
    }
}

/// Stopping a helper blocked reading the build's own pipe (macOS).
#[cfg(target_os = "macos")]
mod interrupt {
    use bald_par::Once;
    use std::os::unix::thread::JoinHandleExt;
    use std::time::Duration;

    extern "C" fn interrupted(_: libc::c_int) {}

    /// A no-op `SIGUSR1` handler without `SA_RESTART`, so a blocked read
    /// returns `EINTR`. False when the process already handles `SIGUSR1`.
    pub(super) fn install() -> bool {
        static INSTALLED: Once<bool> = Once::new();
        *INSTALLED.get_or_init(|| {
            // SAFETY: sigaction reads and writes live, zero-initialized
            // structures; the handler does nothing.
            unsafe {
                let mut old: libc::sigaction = std::mem::zeroed();
                if libc::sigaction(libc::SIGUSR1, std::ptr::null(), &mut old) != 0 || old.sa_sigaction != libc::SIG_DFL
                {
                    return false;
                }
                let mut action: libc::sigaction = std::mem::zeroed();
                action.sa_sigaction = interrupted as extern "C" fn(libc::c_int) as libc::sighandler_t;
                libc::sigemptyset(&mut action.sa_mask);
                libc::sigaction(libc::SIGUSR1, &action, std::ptr::null_mut()) == 0
            }
        })
    }

    /// Signal the helper until it has returned: a signal sent just before
    /// it enters a read does not stop that read.
    pub(super) fn until_finished<T>(helper: &std::thread::JoinHandle<T>) {
        let thread = helper.as_pthread_t();
        while !helper.is_finished() {
            // SAFETY: the thread is not joined yet, so its handle is valid.
            unsafe { libc::pthread_kill(thread, libc::SIGUSR1) };
            std::thread::sleep(Duration::from_micros(100));
        }
    }
}

fn wait_for_writable(fd: RawFd) {
    let mut pollfd = libc::pollfd { fd, events: libc::POLLOUT, revents: 0 };
    // SAFETY: one initialized pollfd.
    unsafe { libc::poll(&mut pollfd, 1, -1) };
}

/// Reader and writer for the build's jobserver, and whether the reader is
/// the build's own blocking description rather than a private one.
#[cfg(target_os = "linux")]
fn open(auth: &str) -> Option<(File, File, bool)> {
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
        return Some((reader, reopen(node.as_raw_fd(), true)?, false));
    }
    let (read, write) = auth.split_once(',')?;
    let (read, write) = (read.parse::<RawFd>().ok()?, write.parse::<RawFd>().ok()?);
    // Make can advertise descriptors a recipe did not inherit. Check both
    // ends still refer to the same pipe before treating bytes as tokens.
    if pipe_id::<{ libc::O_RDONLY }>(read)? != pipe_id::<{ libc::O_WRONLY }>(write)? {
        return None;
    }
    Some((reopen(read, false)?, reopen(write, true)?, false))
}

#[cfg(target_os = "macos")]
fn open(auth: &str) -> Option<(File, File, bool)> {
    use std::os::unix::fs::MetadataExt;
    if let Some(path) = auth.strip_prefix("fifo:") {
        // Opening a device can act on it: check the node first, then that
        // both opens reached that FIFO, whatever replaced the path since.
        let id = |metadata: std::fs::Metadata| metadata.file_type().is_fifo().then(|| (metadata.dev(), metadata.ino()));
        let node = id(std::fs::metadata(path).ok()?)?;
        let open = |write: bool| {
            let file = OpenOptions::new()
                .read(!write)
                .write(write)
                .custom_flags(libc::O_NONBLOCK | libc::O_CLOEXEC)
                .open(path)
                .ok()?;
            (id(file.metadata().ok()?)? == node).then_some(file)
        };
        // Open the reader first: a non-blocking FIFO writer needs one.
        let reader = open(false)?;
        return Some((reader, open(true)?, false));
    }
    let (read, write) = auth.split_once(',')?;
    let (read, write) = (read.parse::<RawFd>().ok()?, write.parse::<RawFd>().ok()?);
    // Make can advertise descriptors a recipe did not inherit. The two ends
    // of a macOS pipe have different inodes: check each names the other.
    let (reader, reader_peer) = pipe_handles::<{ libc::O_RDONLY }>(read)?;
    let (writer, writer_peer) = pipe_handles::<{ libc::O_WRONLY }>(write)?;
    if reader_peer != writer || writer_peer != reader {
        return None;
    }
    let duplicate = |fd: RawFd| {
        // SAFETY: F_DUPFD_CLOEXEC returns a new descriptor or -1.
        let copy = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 0) };
        // SAFETY: copy is a fresh descriptor owned here.
        (copy >= 0).then(|| File::from(unsafe { OwnedFd::from_raw_fd(copy) }))
    };
    Some((duplicate(read)?, duplicate(write)?, true))
}

#[cfg(target_os = "linux")]
fn pipe_id<const ACCESS: i32>(fd: RawFd) -> Option<(libc::dev_t, libc::ino_t)> {
    let mut stat = std::mem::MaybeUninit::uninit();
    // SAFETY: F_GETFL takes no extra argument. fstat initializes stat on success.
    unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        if flags < 0 || flags & libc::O_ACCMODE != ACCESS || libc::fstat(fd, stat.as_mut_ptr()) != 0 {
            return None;
        }
        let stat = stat.assume_init();
        (stat.st_mode & libc::S_IFMT == libc::S_IFIFO).then_some((stat.st_dev, stat.st_ino))
    }
}

/// A pipe end's kernel handle and its peer's, if `fd` is a pipe opened for
/// `ACCESS` (`struct pipe_fdinfo` from `<sys/proc_info.h>`).
#[cfg(target_os = "macos")]
fn pipe_handles<const ACCESS: i32>(fd: RawFd) -> Option<(u64, u64)> {
    #[repr(C)]
    struct PipeFdInfo {
        // struct proc_fileinfo
        open_flags: u32,
        status: u32,
        offset: libc::off_t,
        kind: i32,
        guard_flags: u32,
        // struct pipe_info
        stat: libc::vinfo_stat,
        handle: u64,
        peer: u64,
        pipe_status: libc::c_int,
        reserved: libc::c_int,
    }
    const PROC_PIDFDPIPEINFO: libc::c_int = 6;
    let mut info = std::mem::MaybeUninit::<PipeFdInfo>::zeroed();
    let size = libc::c_int::try_from(std::mem::size_of::<PipeFdInfo>()).ok()?;
    // SAFETY: F_GETFL takes no extra argument; proc_pidfdinfo writes at most
    // `size` bytes into the zeroed buffer, every bit pattern of which is valid.
    let info = unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        if flags < 0 || flags & libc::O_ACCMODE != ACCESS {
            return None;
        }
        let written = libc::proc_pidfdinfo(libc::getpid(), fd, PROC_PIDFDPIPEINFO, info.as_mut_ptr().cast(), size);
        if written != size {
            return None;
        }
        info.assume_init()
    };
    Some((info.handle, info.peer))
}

#[cfg(test)]
mod tests {
    use super::Slots;
    use std::fs::OpenOptions;
    use std::io::{Read, Write};
    use std::os::fd::{AsRawFd, OwnedFd};
    use std::os::unix::fs::OpenOptionsExt;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::{Duration, Instant};

    /// Jobs started on a test's own pool, as a link starts them.
    #[expect(clippy::disallowed_methods, reason = "a root: a test's own gated pool")]
    fn spawn_on(pool: &rayon::ThreadPool, f: impl FnOnce(&bald_par::Par) + Send + 'static) {
        bald_par::Par::spawn_on(pool, f);
    }

    fn eventually(check: impl Fn() -> bool) {
        let start = Instant::now();
        while !check() {
            assert!(start.elapsed() < Duration::from_secs(10), "timed out");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    /// A jobserver in each form this platform reads: its auth string, and
    /// the build's own reader and writer for it.
    fn jobservers() -> Vec<(String, std::fs::File, std::fs::File)> {
        let (read, write) = std::io::pipe().unwrap();
        let pipe = format!("{},{}", read.as_raw_fd(), write.as_raw_fd());
        vec![(pipe, std::fs::File::from(OwnedFd::from(read)), std::fs::File::from(OwnedFd::from(write))), fifo()]
    }

    fn fifo() -> (String, std::fs::File, std::fs::File) {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let name = format!("bald-jobserver-test-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let path = std::env::temp_dir().join(name);
        let _ = std::fs::remove_file(&path);
        let name = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
        // SAFETY: name is NUL-terminated.
        assert_eq!(unsafe { libc::mkfifo(name.as_ptr(), 0o600) }, 0);
        let reader = OpenOptions::new().read(true).custom_flags(libc::O_NONBLOCK).open(&path).unwrap();
        let writer = OpenOptions::new().write(true).open(&path).unwrap();
        (format!("fifo:{}", path.display()), reader, writer)
    }

    #[test]
    fn leases_tokens_for_waiting_workers_and_returns_idle_ones() {
        for (auth, mut read, mut write) in jobservers() {
            write.write_all(b"ab").unwrap();
            let slots = Slots::start(&auth, true).unwrap();
            // The client opened the FIFO by path; open ends keep it working.
            if let Some(path) = auth.strip_prefix("fifo:") {
                std::fs::remove_file(path).unwrap();
            }
            let gate = slots.shared.gate.clone();
            let pool = rayon::ThreadPoolBuilder::new().num_threads(4).worker_gate(Some(gate.clone())).build().unwrap();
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
            // Worker 0 plus one worker per token in the pipe.
            assert!(peak.into_inner() <= 3);
            assert_eq!(slots.held(), 2, "{auth}");
            // Idle tokens go back to the build.
            // The helper releases its lock before writing the idle tokens back.
            eventually(|| slots.shared.queued() == 2);
            let mut tokens = [0; 2];
            read.read_exact(&mut tokens).unwrap();
            tokens.sort();
            assert_eq!(&tokens, b"ab");
            drop(pool);
            drop(slots);
        }
    }

    #[test]
    fn cancelling_a_competing_process_returns_each_token_once() {
        const CHILD: &str = "BALD_TEST_COMPETING_FIFO";
        if let Ok(auth) = std::env::var(CHILD) {
            let client = Slots::start(&auth, true).unwrap();
            let gate = client.shared.gate.clone();
            // One free byte, then the one returned by the other process.
            for _ in 0..2 {
                assert!(gate.lease_for(Duration::from_secs(10)));
            }
            assert_eq!(gate.leased(), 2);
            let pending = gate.clone();
            let waiter = std::thread::spawn(move || pending.lease_for(Duration::from_secs(60)));
            eventually(|| gate.wanted() == 1);
            assert_eq!(client.shared.queued(), 0);
            // Cancel with both bytes leased and an unsatisfied request.
            // Shutdown must wake the waiter before its own deadline.
            drop(client);
            assert!(waiter.join().unwrap());
            assert_eq!(gate.tokens(), 0);
            return;
        }

        let (auth, mut reader, mut writer) = fifo();
        let peer = Slots::start(&auth, true).unwrap();
        writer.write_all(&[0, 0xff]).unwrap();
        assert!(peer.shared.gate.lease_for(Duration::from_secs(10)));
        assert_eq!(peer.shared.queued(), 1);
        let mut child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "tests::cancelling_a_competing_process_returns_each_token_once"])
            .env(CHILD, &auth)
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(20);
        let mut released = false;
        let status = loop {
            if !released && peer.shared.queued() == 0 {
                released = true;
                peer.shared.gate.release_lease();
            }
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                std::fs::remove_file(auth.strip_prefix("fifo:").unwrap()).unwrap();
                panic!("jobserver client did not shut down");
            }
            std::thread::sleep(Duration::from_millis(1));
        };
        std::fs::remove_file(auth.strip_prefix("fifo:").unwrap()).unwrap();
        assert!(status.success() && released);
        drop(peer);
        // Count duplicates as failures too. The FIFO reader is nonblocking.
        let mut bytes = [0; 2];
        reader.read_exact(&mut bytes).unwrap();
        bytes.sort();
        assert_eq!(bytes, [0, 0xff]);
        assert_eq!(reader.read_exact(&mut [0]).unwrap_err().kind(), std::io::ErrorKind::WouldBlock);
    }

    #[test]
    fn an_external_lease_returns_its_token_without_further_demand() {
        let (mut read, mut write) = std::io::pipe().unwrap();
        let auth = format!("{},{}", read.as_raw_fd(), write.as_raw_fd());
        let slots = Slots::start(&auth, true).unwrap();
        // Let the helper go idle before a single caller takes the only token.
        std::thread::sleep(Duration::from_millis(20));
        write.write_all(b"z").unwrap();
        assert!(slots.shared.gate.lease_for(Duration::from_secs(2)));
        slots.shared.gate.release_lease();
        eventually(|| slots.shared.queued() == 1);
        let mut token = [0];
        read.read_exact(&mut token).unwrap();
        assert_eq!(&token, b"z");
    }

    /// The helper reads macOS's shared pipe blocking; a token another
    /// process took first leaves it waiting. Dropping the slots must still
    /// stop it, and hand back what it read.
    #[test]
    fn stops_a_helper_waiting_for_a_token() {
        let mut forms = jobservers();
        for (auth, _, _) in &forms[1..] {
            std::fs::remove_file(auth.strip_prefix("fifo:").unwrap()).unwrap();
        }
        let (auth, mut read, mut write) = forms.swap_remove(0);
        let slots = Slots::start(&auth, true).unwrap();
        let gate = slots.shared.gate.clone();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).worker_gate(Some(gate)).build().unwrap();
        let (sender, receiver) = std::sync::mpsc::channel();
        // Worker 1 waits for a token that never comes.
        spawn_on(&pool, move |_| sender.send(()).unwrap());
        spawn_on(&pool, |_| std::thread::sleep(Duration::from_millis(200)));
        std::thread::sleep(Duration::from_millis(20));
        let start = Instant::now();
        drop(slots);
        assert!(start.elapsed() < Duration::from_secs(2));
        receiver.recv().unwrap();
        drop(pool);
        // Nothing was taken, so the pipe is empty and still works.
        write.write_all(b"z").unwrap();
        let mut token = [0];
        read.read_exact(&mut token).unwrap();
        assert_eq!(&token, b"z");
    }

    /// A blocking read that lost its token to another process returns once
    /// shutdown signals the helper.
    #[cfg(target_os = "macos")]
    #[test]
    fn interrupts_a_blocked_read() {
        assert!(super::interrupt::install());
        let (mut read, write) = std::io::pipe().unwrap();
        let helper = std::thread::spawn(move || {
            let mut token = [0];
            read.read(&mut token).map_err(|error| error.kind())
        });
        std::thread::sleep(Duration::from_millis(20));
        let start = Instant::now();
        super::interrupt::until_finished(&helper);
        assert!(start.elapsed() < Duration::from_secs(2));
        assert_eq!(helper.join().unwrap(), Err(std::io::ErrorKind::Interrupted));
        drop(write);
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
