//! Operations on foreign records, including a nullable callback, an
//! unaligned integer, private padding and a deliberately skipped member.
use std::hash::{Hash, Hasher};

#[derive(Default)]
struct Trace(Vec<u8>);

impl Hasher for Trace {
    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
    fn finish(&self) -> u64 {
        self.0.len() as u64
    }
}

fn bytes<T: Hash>(x: &T) -> Vec<u8> {
    let mut trace = Trace::default();
    x.hash(&mut trace);
    trace.0
}
extern "C" fn first() {
    // Make these observably distinct to the optimizer.
    std::hint::black_box(1);
}
extern "C" fn second() {
    std::hint::black_box(2);
}

fn action(cb: Option<extern "C" fn()>) -> libc::sigaction {
    // SAFETY: the Linux action here contains only integers, a signal
    // bitmap and a nullable function pointer. No handler is installed.
    let mut x: libc::sigaction = unsafe { std::mem::zeroed() };
    x.sa_flags = 17;
    x.sa_restorer = cb;
    x
}
pub fn run() {
    // SAFETY: getpid takes no arguments and has no caller preconditions.
    assert!(unsafe { libc::getpid() } > 0);
    for cb in [None, Some(first as extern "C" fn()), Some(second as extern "C" fn())] {
        let x = action(cb);
        let pointer = cb.map(|p| unsafe { std::mem::transmute::<extern "C" fn(), *const ()>(p) });
        let mut expected = Trace::default();
        x.sa_sigaction.hash(&mut expected);
        x.sa_mask.hash(&mut expected);
        x.sa_flags.hash(&mut expected);
        pointer.hash(&mut expected);
        assert_eq!(bytes(&x), expected.0);
        let printed = format!(
            "sigaction {{ sa_sigaction: {:?}, sa_mask: {:?}, sa_flags: {:?}, sa_restorer: {:?} }}",
            x.sa_sigaction, x.sa_mask, x.sa_flags, pointer
        );
        assert_eq!(format!("{:?}", x), printed);
        assert!(x == action(cb));
        let mut changed = x;
        changed.sa_flags += 1;
        assert!(x != changed);
    }
    assert!(action(Some(first)) != action(None));
    assert!(action(Some(first)) != action(Some(second)));

    for word in [0u64, 1, 1 << 63, u64::MAX] {
        let event = libc::epoll_event { events: 7, u64: word };
        let other = libc::epoll_event { events: 7, u64: !word };
        assert!(event == event && event != other);
        let mut expected = Trace::default();
        7u32.hash(&mut expected);
        word.hash(&mut expected);
        assert_eq!(bytes(&event), expected.0);
        assert_eq!(format!("{:?}", event), format!("epoll_event {{ events: 7, u64: {word} }}"));
    }

    // SAFETY: on x86-64 Linux these two C records contain zero-valid
    // integers, one raw pointer and possibly uninitialized padding.
    let mut s: libc::sigevent = unsafe { std::mem::zeroed() };
    s.sigev_signo = 4;
    s.sigev_notify = 8;
    s.sigev_notify_thread_id = 19;
    let mut expected = Trace::default();
    s.sigev_value.hash(&mut expected);
    s.sigev_signo.hash(&mut expected);
    s.sigev_notify.hash(&mut expected);
    s.sigev_notify_thread_id.hash(&mut expected);
    let mut other = s;
    assert!(s == other);
    other.sigev_notify_thread_id = 2;
    assert!(s != other);
    assert_eq!(bytes(&s), expected.0);
    let status: libc::stat = unsafe { std::mem::zeroed() };
    assert!(format!("{:?}", status).contains("Padding<i32>"));
    let mut changed = status;
    assert!(status == changed);
    changed.st_dev = 11;
    assert!(status != changed);
    assert_ne!(bytes(&status), bytes(&changed));
}
