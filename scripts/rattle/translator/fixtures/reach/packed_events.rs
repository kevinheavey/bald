//! Exchange adjacent event records with Linux. Copy each packed field
//! by value so that even assertions cannot form unaligned references.
pub fn run() {
    assert_eq!(core::mem::size_of::<libc::epoll_event>(), 12);
    assert_eq!(core::mem::align_of::<libc::epoll_event>(), 1);
    // SAFETY: positive counters make both descriptors immediately
    // readable. The initialized buffers cover the requested records
    // and stay local for the duration of the system calls.
    unsafe {
        let queue = libc::epoll_create1(libc::EPOLL_CLOEXEC);
        assert!(queue >= 0);
        let flags = libc::fcntl(queue, libc::F_GETFD);
        assert_eq!(flags & libc::FD_CLOEXEC, libc::FD_CLOEXEC);
        assert!(flags >= 0);
        let status = libc::fcntl(queue, libc::F_SETFD, flags);
        assert_eq!(status, 0);
        let a = libc::eventfd(1, libc::EFD_CLOEXEC);
        let b = libc::eventfd(1, libc::EFD_CLOEXEC);
        assert!(a >= 0 && b >= 0);
        let one = 0xfedc_ba98_7654_3210u64;
        let two = 0x0011_2233_4455_6677u64;
        let read = libc::EPOLLIN as u32;
        let mut event = libc::epoll_event { events: read, u64: one };
        let mut ready = [libc::epoll_event { events: 0, u64: 0 }; 2];
        assert_eq!(libc::epoll_wait(queue, ready.as_mut_ptr(), 2, 0), 0);
        assert_eq!(libc::epoll_ctl(queue, libc::EPOLL_CTL_ADD, a, &mut event), 0);
        event.u64 = two;
        assert_eq!(libc::epoll_ctl(queue, libc::EPOLL_CTL_ADD, b, &mut event), 0);
        assert_eq!(libc::epoll_wait(queue, ready.as_mut_ptr(), 2, 0), 2);
        let left = ready[0].u64;
        let right = ready[1].u64;
        assert!((left == one && right == two) || (left == two && right == one));
        let left_flags = ready[0].events;
        let right_flags = ready[1].events;
        assert_eq!(left_flags, read);
        assert_eq!(right_flags, read);
        assert_eq!(libc::epoll_ctl(queue, libc::EPOLL_CTL_DEL, a, core::ptr::null_mut()), 0);
        event.u64 = u64::MAX;
        assert_eq!(libc::epoll_ctl(queue, libc::EPOLL_CTL_MOD, b, &mut event), 0);
        assert_eq!(libc::epoll_wait(queue, ready.as_mut_ptr(), 2, 0), 1);
        let changed = ready[0].u64;
        assert_eq!(changed, u64::MAX);
        assert_eq!(libc::epoll_ctl(queue, libc::EPOLL_CTL_DEL, b, core::ptr::null_mut()), 0);
        assert_eq!(libc::epoll_wait(queue, ready.as_mut_ptr(), 2, 0), 0);
        assert_eq!(libc::close(a), 0);
        assert_eq!(libc::close(b), 0);
        assert_eq!(libc::close(queue), 0);
    }
}
