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

use bald_jobserver_tokens::{Jobserver, State};
use bald_par::Mutex;
use nix::errno::Errno;
use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
#[cfg(target_os = "linux")]
use nix::sys::eventfd::{EfdFlags, EventFd};
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
#[cfg(target_os = "macos")]
use std::os::fd::BorrowedFd;
use std::os::fd::{AsFd, RawFd};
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
        self.shared.shutdown(|| {
            if let Some(helper) = self.helper.take() {
                #[cfg(target_os = "macos")]
                if self.shared.blocking {
                    interrupt::until_finished(&helper);
                }
                let _ = helper.join();
            }
        });
    }
}

impl Jobserver for Shared {
    fn with_state<R>(&self, f: impl FnOnce(&mut State) -> R + Send) -> R {
        self.state.with(f)
    }

    fn wanted(&self) -> usize {
        self.gate.wanted()
    }

    fn add_tokens(&self, count: usize) {
        self.gate.add_tokens(count);
    }

    fn take_idle(&self, idle: Duration) -> Result<usize, Option<Duration>> {
        self.gate.take_idle(idle)
    }

    fn open_gate(&self) {
        self.gate.open();
    }

    fn read_token(&self) -> Result<Option<u8>, ErrorKind> {
        let mut token = [0];
        match (&self.reader).read(&mut token) {
            Ok(1) => Ok(Some(token[0])),
            Ok(_) => Ok(None),
            Err(error) => Err(error.kind()),
        }
    }

    /// Tokens waiting in the jobserver now.
    fn queued(&self) -> usize {
        // FIONREAD returns a signed int, exposed as u64 by rustix.
        rustix::io::ioctl_fionread(&self.reader).ok().and_then(|n| i32::try_from(n).ok()).unwrap_or(0) as usize
    }

    fn write_token(&self, token: u8) -> Result<(), ErrorKind> {
        (&self.writer).write_all(&[token]).map_err(|error| error.kind())
    }

    fn wait_writable(&self) {
        let mut fds = [PollFd::new(self.writer.as_fd(), PollFlags::POLLOUT)];
        let _ = poll(&mut fds, 100u8);
    }

    fn signal(&self) {
        self.wake.signal();
    }
}

impl Shared {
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
                PollFd::new(self.wake.read.as_fd(), PollFlags::POLLIN),
                PollFd::new(self.reader.as_fd(), PollFlags::POLLIN),
            ];
            let count = if reading { 2 } else { 1 };
            let timeout = timeout.map_or(PollTimeout::NONE, |wait| {
                PollTimeout::try_from(wait.as_millis().max(1)).unwrap_or(PollTimeout::MAX)
            });
            match poll(&mut fds[..count], timeout) {
                Err(Errno::EINTR) => continue,
                Err(_) => return,
                Ok(_) => {}
            }
            self.wake.drain();
            let events = fds[1].revents().unwrap_or_else(PollFlags::empty);
            if events.intersects(PollFlags::POLLHUP | PollFlags::POLLERR) && !events.contains(PollFlags::POLLIN) {
                return;
            }
            // A worker's own read found the pipe empty, so this token is new:
            // the build's queued jobs come first.
            if self.build_first && events.contains(PollFlags::POLLIN) {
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
    #[cfg(target_os = "linux")]
    read: EventFd,
    #[cfg(target_os = "macos")]
    read: std::io::PipeReader,
    #[cfg(target_os = "macos")]
    write: std::io::PipeWriter,
}

#[cfg(target_os = "linux")]
impl Wake {
    fn new() -> Option<Self> {
        let read = EventFd::from_flags(EfdFlags::EFD_CLOEXEC | EfdFlags::EFD_NONBLOCK).ok()?;
        Some(Self { read })
    }

    fn signal(&self) {
        let _ = self.read.write(1);
    }

    fn drain(&self) {
        let _ = self.read.read();
    }
}

#[cfg(target_os = "macos")]
impl Wake {
    fn new() -> Option<Self> {
        use nix::fcntl::{FcntlArg, OFlag, fcntl};
        let (read, write) = std::io::pipe().ok()?;
        for fd in [read.as_fd(), write.as_fd()] {
            fcntl(fd, FcntlArg::F_SETFL(OFlag::O_NONBLOCK)).ok()?;
        }
        Some(Self { read, write })
    }

    fn signal(&self) {
        // A full pipe already holds a wake.
        let _ = nix::unistd::write(&self.write, &[1]);
    }

    fn drain(&self) {
        let _ = nix::unistd::read(&self.read, &mut [0; 64]);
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
            use nix::sys::signal::{SaFlags, SigAction, SigHandler, SigSet, Signal};
            let action: libc::sigaction =
                SigAction::new(SigHandler::Handler(interrupted), SaFlags::empty(), SigSet::empty()).into();
            let signal = Signal::SIGUSR1 as libc::c_int;
            // SAFETY: the query writes a live record before it is read.
            // Install the no-op handler only over the default disposition.
            unsafe {
                let mut old = std::mem::MaybeUninit::<libc::sigaction>::uninit();
                libc::sigaction(signal, std::ptr::null(), old.as_mut_ptr()) == 0
                    && old.assume_init().sa_sigaction == libc::SIG_DFL
                    && libc::sigaction(signal, &action, std::ptr::null_mut()) == 0
            }
        })
    }

    /// Signal the helper until it has returned: a signal sent just before
    /// it enters a read does not stop that read.
    pub(super) fn until_finished<T>(helper: &std::thread::JoinHandle<T>) {
        let thread = helper.as_pthread_t();
        while !helper.is_finished() {
            let _ = nix::sys::pthread::pthread_kill(thread, nix::sys::signal::Signal::SIGUSR1);
            std::thread::sleep(Duration::from_micros(100));
        }
    }
}

/// Reader and writer for the build's jobserver, and whether the reader is
/// the build's own blocking description rather than a private one.
#[cfg(target_os = "linux")]
fn open(auth: &str) -> Option<(File, File, bool)> {
    use std::os::fd::AsRawFd;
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
        // SAFETY: `pipe_handles` found this descriptor open. Make owns it and
        // leaves it open for the recipe's lifetime.
        unsafe { BorrowedFd::borrow_raw(fd) }.try_clone_to_owned().ok().map(File::from)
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
        let written = libc::proc_pidfdinfo(
            nix::unistd::getpid().as_raw(),
            fd,
            PROC_PIDFDPIPEINFO,
            info.as_mut_ptr().cast(),
            size,
        );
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
    use bald_jobserver_tokens::Jobserver as _;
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

    #[test]
    fn wake_coalesces_notifications_and_drain_never_blocks() {
        use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
        use std::os::fd::AsFd;
        let wake = super::Wake::new().unwrap();
        let mut fds = [PollFd::new(wake.read.as_fd(), PollFlags::POLLIN)];
        wake.drain();
        assert_eq!(poll(&mut fds, PollTimeout::ZERO).unwrap(), 0);
        wake.signal();
        wake.signal();
        assert_eq!(poll(&mut fds, PollTimeout::ZERO).unwrap(), 1);
        wake.drain();
        assert_eq!(poll(&mut fds, PollTimeout::ZERO).unwrap(), 0);
    }

    fn fifo() -> (String, std::fs::File, std::fs::File) {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let name = format!("bald-jobserver-test-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let path = std::env::temp_dir().join(name);
        let _ = std::fs::remove_file(&path);
        nix::unistd::mkfifo(&path, nix::sys::stat::Mode::S_IRUSR | nix::sys::stat::Mode::S_IWUSR).unwrap();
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
    fn cancellation_after_repeated_idle_returns_preserves_byte_multiplicities() {
        for (auth, mut reader, mut writer) in jobservers() {
            let mut issued: Vec<u8> = (0..=255).chain([0, 255, 0, 7]).collect();
            writer.write_all(&issued).unwrap();
            let slots = Slots::start(&auth, false).unwrap();
            if let Some(path) = auth.strip_prefix("fifo:") {
                std::fs::remove_file(path).unwrap();
            }
            let shared = slots.shared.clone();
            let gate = &shared.gate;
            let lease = || assert!(gate.lease_for(Duration::from_secs(2)));
            for _ in &issued {
                lease();
            }
            for count in [1, 17, 129, issued.len()] {
                for _ in 0..count {
                    gate.release_lease();
                }
                eventually(|| shared.queued() == count);
                assert_eq!(gate.tokens(), issued.len() - count);
                for _ in 0..count {
                    lease();
                }
            }
            assert_eq!(gate.leased(), issued.len());
            assert_eq!(shared.queued(), 0);
            let pending = gate.clone();
            let waiter = std::thread::spawn(move || pending.lease_for(Duration::from_secs(10)));
            eventually(|| gate.wanted() == 1);
            drop(slots);
            assert!(waiter.join().unwrap());
            assert_eq!(gate.tokens(), 0);
            assert_eq!(shared.queued(), issued.len());
            let mut returned = vec![0; issued.len()];
            reader.read_exact(&mut returned).unwrap();
            issued.sort_unstable();
            returned.sort_unstable();
            assert_eq!(returned, issued);
        }
    }

    /// A token taken from a full pipe leaves no room to return it: Linux
    /// frees a pipe's room a page at a time. The link must end all the same.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_pipe_that_stays_full_does_not_hold_the_link() {
        let (read, mut write) = std::io::pipe().unwrap();
        let size = nix::fcntl::fcntl(&write, nix::fcntl::FcntlArg::F_GETPIPE_SZ).unwrap();
        write.write_all(&vec![b'+'; size as usize]).unwrap();
        let slots = Slots::start(&format!("{},{}", read.as_raw_fd(), write.as_raw_fd()), true).unwrap();
        assert!(slots.shared.gate.lease_for(Duration::from_secs(2)));
        drop(slots);
        assert!(rustix::io::ioctl_fionread(&read).unwrap() < size as u64);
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
