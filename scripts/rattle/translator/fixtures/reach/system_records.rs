//! Short and full scatter reads, a gather write, an offset write and a
//! kernel-filled array record. The harness supplies separate regular files.
type Filesystem = libc::statfs64;
const BY_FD: unsafe extern "C" fn(i32, *mut Filesystem) -> i32 = libc::fstatfs64;
const BY_PATH: unsafe extern "C" fn(*const i8, *mut Filesystem) -> i32 = libc::statfs64;
pub fn run() {
    // SAFETY: both all-integer records start with valid zeros. The path
    // is NUL-terminated and names the same regular input as fd 0.
    let mut fs_fd = unsafe { core::mem::MaybeUninit::<Filesystem>::zeroed().assume_init() };
    let mut fs_path = unsafe { core::mem::MaybeUninit::<Filesystem>::zeroed().assume_init() };
    let path = b"/proc/self/fd/0\0";
    assert_eq!(unsafe { BY_FD(0, &mut fs_fd) }, 0);
    assert_eq!(unsafe { BY_PATH(path.as_ptr().cast(), &mut fs_path) }, 0);
    assert_eq!(fs_fd.f_type, fs_path.f_type);
    assert!(fs_fd.f_bsize > 0);
    assert_eq!(fs_fd.f_bsize, fs_path.f_bsize);
    assert_eq!(unsafe { BY_FD(-1, &mut fs_fd) }, -1);

    // SAFETY: fd 0 is the harness's 20-byte regular file. On success
    // fstat initializes the data fields. Leave its reserved slots alone.
    let mut meta = core::mem::MaybeUninit::<libc::stat>::uninit();
    assert_eq!(unsafe { libc::fstat(0, meta.as_mut_ptr()) }, 0);
    let info = unsafe { meta.assume_init() };
    assert_eq!(info.st_size, 20);
    assert!(info.st_ino != 0);

    // SAFETY: the kernel writes to an aligned zeroed integer record.
    // Its type and the foreign function have the same Rust spelling.
    let mut stats = unsafe { core::mem::MaybeUninit::<libc::sysinfo>::zeroed().assume_init() };
    assert_eq!(unsafe { libc::sysinfo(&mut stats) }, 0);
    assert!(stats.totalram > 0);
    assert!(stats.mem_unit > 0);
    assert_eq!(stats._f.len(), 0);

    // SAFETY: a process cannot be its own child. Use WNOHANG, pass a
    // real siginfo_t and never inspect the output on this error path.
    let mut signal = core::mem::MaybeUninit::<libc::siginfo_t>::uninit();
    let me = unsafe { libc::getpid() } as u32;
    let status = unsafe { libc::waitid(libc::P_PID, me, signal.as_mut_ptr(), libc::WEXITED | libc::WNOHANG) };
    assert_eq!(status, -1);

    // SAFETY: the selected open_how consists of three u64 values.
    // A consumer may use its fields but cannot create a struct literal.
    let mut options = unsafe { core::mem::MaybeUninit::<libc::open_how>::zeroed().assume_init() };
    options.flags = 9;
    assert_eq!(options.flags, 9);
    assert_eq!(options.mode, 0);
    assert_eq!(options.resolve, 0);

    // SAFETY: the empty integer bitset contains no descriptors. The
    // zero timeout makes this a poll. All mutable objects are disjoint.
    let mut empty = unsafe { core::mem::MaybeUninit::<libc::fd_set>::zeroed().assume_init() };
    let mut now = libc::timeval { tv_sec: 0, tv_usec: 0 };
    let ready = unsafe { libc::select(0, &mut empty, core::ptr::null_mut(), core::ptr::null_mut(), &mut now) };
    assert_eq!(ready, 0);

    // Both records have one array of 16 u64s and no padding in this
    // target ABI. Check the actual representation against a separate
    // model after every insertion and removal, including word boundaries.
    // SAFETY: both sets are initialized and all indices fit in 1024 bits.
    let mut cpus = unsafe { core::mem::MaybeUninit::<libc::cpu_set_t>::zeroed().assume_init() };
    let mut expected = [0u64; 16];
    for index in 0usize..1024 {
        let fd = index as i32;
        let word = index / 64;
        let mask = 1u64 << (index % 64);
        unsafe {
            assert!(!libc::FD_ISSET(fd, &empty));
            assert!(!libc::CPU_ISSET(index, &cpus));
            libc::FD_SET(fd, &mut empty);
            libc::CPU_SET(index, &mut cpus);
            assert!(libc::FD_ISSET(fd, &empty));
            assert!(libc::CPU_ISSET(index, &cpus));
            expected[word] |= mask;
            assert_eq!(*(&empty as *const libc::fd_set as *const [u64; 16]), expected);
            assert_eq!(*(&cpus as *const libc::cpu_set_t as *const [u64; 16]), expected);
            if index % 3 == 0 {
                libc::FD_CLR(fd, &mut empty);
                libc::CPU_CLR(index, &mut cpus);
                assert!(!libc::FD_ISSET(fd, &empty));
                assert!(!libc::CPU_ISSET(index, &cpus));
                expected[word] &= !mask;
                assert_eq!(*(&empty as *const libc::fd_set as *const [u64; 16]), expected);
                assert_eq!(*(&cpus as *const libc::cpu_set_t as *const [u64; 16]), expected);
            }
        }
    }
    // SAFETY: Zero the initialized sets before passing the one real
    // descriptor (standard input, a regular file) to select.
    unsafe {
        libc::FD_ZERO(&mut empty);
        libc::CPU_ZERO(&mut cpus);
        assert_eq!(*(&empty as *const libc::fd_set as *const [u64; 16]), [0u64; 16]);
        assert_eq!(*(&cpus as *const libc::cpu_set_t as *const [u64; 16]), [0u64; 16]);
        libc::FD_SET(0, &mut empty);
        let mut timeout = libc::timeval { tv_sec: 0, tv_usec: 0 };
        assert_eq!(libc::select(1, &mut empty, core::ptr::null_mut(), core::ptr::null_mut(), &mut timeout), 1);
        assert!(libc::FD_ISSET(0, &empty));
    }

    // SAFETY: operations use the same native storage between successful
    // initialization and destruction. No child is launched.
    let mut attrs = core::mem::MaybeUninit::<libc::posix_spawnattr_t>::uninit();
    let p = attrs.as_mut_ptr();
    assert_eq!(unsafe { libc::posix_spawnattr_init(p) }, 0);
    let mut flags = -1i16;
    assert_eq!(unsafe { libc::posix_spawnattr_getflags(p, &mut flags) }, 0);
    assert_eq!(flags, 0);
    let change = libc::POSIX_SPAWN_SETPGROUP as i16;
    assert_eq!(unsafe { libc::posix_spawnattr_setflags(p, change) }, 0);
    assert_eq!(unsafe { libc::posix_spawnattr_getflags(p, &mut flags) }, 0);
    assert_eq!(flags, change);
    assert_eq!(unsafe { libc::posix_spawnattr_destroy(p) }, 0);

    // SAFETY: the input is NUL terminated. The end slot is initialized,
    // valid for one pointer and disjoint from the input.
    let text = b"-0x2az\0";
    let mut end = core::ptr::null_mut();
    let first = text.as_ptr().cast::<i8>();
    assert_eq!(unsafe { libc::strtol(first, &mut end, 0) }, -42);
    assert_eq!(end as *const i8, unsafe { first.add(5) });
    assert_eq!(unsafe { libc::strtol(end, &mut end, 10) }, 0);
    assert_eq!(end as *const i8, unsafe { first.add(5) });

    // Linux group 0 is present on the test host. Keep the buffer live
    // throughout the lookup. On success the output slot points to grp.
    let mut grp = libc::group {
        gr_name: core::ptr::null_mut(),
        gr_passwd: core::ptr::null_mut(),
        gr_gid: 1,
        gr_mem: core::ptr::null_mut(),
    };
    let mut buffer = [0i8; 16384];
    let mut result = core::ptr::null_mut();
    let record = &raw mut grp;
    // SAFETY: the record, scratch bytes and pointer slot are writable
    // disjoint live storage, with the byte count taken from the array.
    let status = unsafe { libc::getgrgid_r(0, record, buffer.as_mut_ptr(), buffer.len(), &mut result) };
    assert_eq!(status, 0);
    assert_eq!(result, record);
    assert_eq!(grp.gr_gid, 0);
    assert!(!grp.gr_name.is_null());
    assert!(!grp.gr_mem.is_null());
    // SAFETY: getgrgid takes a numeric ID. Do not read or retain its shared result.
    assert!(!unsafe { libc::getgrgid(0) }.is_null());

    // SAFETY: on Linux these two records contain only integers, arrays
    // of integers or nested integer records. Zero is valid throughout.
    let mut signals = unsafe { core::mem::MaybeUninit::<libc::sigset_t>::zeroed().assume_init() };
    let mut usage = unsafe { core::mem::MaybeUninit::<libc::rusage>::zeroed().assume_init() };
    usage.ru_utime.tv_usec = -1;
    usage.ru_stime.tv_usec = -1;
    usage.ru_maxrss = -1;
    // SAFETY: the records are initialized, local and writable. None of
    // these calls changes which signals the process itself can receive.
    unsafe {
        assert_eq!(libc::sigemptyset(&mut signals), 0);
        assert_eq!(libc::sigismember(&signals, libc::SIGUSR1), 0);
        assert_eq!(libc::sigaddset(&mut signals, libc::SIGUSR1), 0);
        assert_eq!(libc::sigismember(&signals, libc::SIGUSR1), 1);
        assert_eq!(libc::sigdelset(&mut signals, libc::SIGUSR1), 0);
        assert_eq!(libc::sigismember(&signals, libc::SIGUSR1), 0);
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, &mut usage), 0);
    }
    assert!(usage.ru_utime.tv_usec >= 0 && usage.ru_utime.tv_usec < 1_000_000);
    assert!(usage.ru_stime.tv_usec >= 0 && usage.ru_stime.tv_usec < 1_000_000);
    assert!(usage.ru_maxrss >= 0);

    let mut info = libc::utsname {
        sysname: [-1; 65],
        nodename: [-1; 65],
        release: [-1; 65],
        version: [-1; 65],
        machine: [-1; 65],
        domainname: [-1; 65],
    };
    // SAFETY: info is an initialized, writable utsname on this target.
    assert_eq!(unsafe { libc::uname(&mut info) }, 0);
    assert!(info.sysname.starts_with(&[76, 105, 110, 117, 120, 0]));
    assert!(info.machine.starts_with(&[120, 56, 54, 95, 54, 52, 0]));
    assert!(info.release.contains(&0));
    assert!(info.version.contains(&0));
    assert!(info.domainname.contains(&0));
    assert!(info.nodename.contains(&0));
    let mut first = [42u8; 5];
    let mut rest = [43u8; 8];
    let iov = [
        libc::iovec { iov_base: first.as_mut_ptr().cast(), iov_len: 5 },
        libc::iovec { iov_base: rest.as_mut_ptr().cast(), iov_len: 8 },
    ];
    // SAFETY: each pointer names its own live and writable byte array.
    // The descriptor arrays stay valid for the duration of every call.
    unsafe {
        assert_eq!(libc::readv(-1, iov.as_ptr(), 2), -1);
        assert_eq!(libc::readv(0, iov.as_ptr(), 2), 13);
        let backwards = [iov[1], iov[0]];
        assert_eq!(libc::writev(1, backwards.as_ptr(), 2), 13);
        assert_eq!(libc::readv(0, iov.as_ptr(), 2), 7);
        assert_eq!(libc::pwritev(1, iov.as_ptr(), 2, 32), 13);
        assert_eq!(libc::readv(0, iov.as_ptr(), 2), 0);
        assert_eq!(libc::writev(1, iov.as_ptr(), 1), 5);
    }
    wait_cases();
}

// Keep the complete table for a byte-for-byte comparison with the Rust
// provider. Each row contains all eight results, including full integers.
fn wait_cases() {
    const STOPPED: bool = libc::WIFSTOPPED(0x137f);
    const STATUS: i32 = libc::WEXITSTATUS(0xa500);
    assert!(STOPPED);
    assert_eq!(STATUS, 165);
    let mut rows = [0i32; 2048];
    let mut group = 0;
    while group < 256 {
        let mut i = 0usize;
        while i < 256 {
            let status = group * 256 + i as i32;
            rows[8 * i] = libc::WIFSTOPPED(status) as i32;
            rows[8 * i + 1] = libc::WSTOPSIG(status);
            rows[8 * i + 2] = libc::WIFCONTINUED(status) as i32;
            rows[8 * i + 3] = libc::WIFSIGNALED(status) as i32;
            rows[8 * i + 4] = libc::WTERMSIG(status);
            rows[8 * i + 5] = libc::WIFEXITED(status) as i32;
            rows[8 * i + 6] = libc::WEXITSTATUS(status);
            rows[8 * i + 7] = libc::WCOREDUMP(status) as i32;
            i += 1;
        }
        let packet = libc::iovec { iov_base: rows.as_mut_ptr().cast(), iov_len: 8192 };
        // SAFETY: all 2048 integers are initialized and live through
        // the call. Only the portion following the I/O sample is written.
        let offset = 45 + 8192 * group as i64;
        assert_eq!(unsafe { libc::pwritev(1, &packet, 1, offset) }, 8192);
        group += 1;
    }
}
