//! Run only as a separate single-threaded executable on Linux x86-64.
pub fn run() {
    // SAFETY: no other threads exist in this test process. The child
    // returns directly from main. The parent waits for that child only.
    let child = unsafe { libc::fork() };
    assert!(child >= 0);
    if child == 0 {
        return;
    }
    // SAFETY: the record contains only integers, including its padding
    // array. Starting at zero initializes even bytes waitid might skip.
    let mut info = unsafe { core::mem::MaybeUninit::<libc::siginfo_t>::zeroed().assume_init() };
    assert_eq!(unsafe { libc::waitid(libc::P_PID, child as u32, &mut info, libc::WEXITED) }, 0);
    assert_eq!(info.si_signo, libc::SIGCHLD);
    assert_eq!(info.si_code, libc::CLD_EXITED);
    // SAFETY: waitid returned the SIGCHLD payload, as checked above.
    assert_eq!(unsafe { info.si_pid() }, child);
    assert_eq!(unsafe { info.si_status() }, 0);
    // Independent x86-64 Linux ABI offsets. Vary every exit status,
    // retain an unrelated UID between the two values and check both.
    for status in 0i32..256i32 {
        let id = 15000 + status * 13;
        let ptr = (&raw mut info).cast::<u8>();
        // SAFETY: all three writes are aligned and within the active
        // 32-byte SIGCHLD payload, which starts at offset 16.
        unsafe {
            ptr.add(16).cast::<i32>().write(id);
            ptr.add(20).cast::<u32>().write(0xfedc_ba98);
            ptr.add(24).cast::<i32>().write(status);
            assert_eq!(info.si_pid(), id);
            assert_eq!(info.si_status(), status);
        }
    }
}
