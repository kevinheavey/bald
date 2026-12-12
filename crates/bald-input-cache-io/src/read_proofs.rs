use ::std::sync::atomic::{AtomicBool, Ordering};
static INTERRUPTED: AtomicBool = AtomicBool::new(false);

// The descriptor carries up to three events. Each positive event places
// exactly its returned prefix in the supplied spare capacity.
mod std {
    pub mod fs {
        pub struct File {
            pub events: [u8; 3],
            pub bytes: [u8; 3],
            pub calls: usize,
            pub read: usize,
            pub expected: usize,
        }
    }
    pub mod os {
        pub mod fd {
            pub trait AsRawFd {
                fn as_raw_fd(&mut self) -> &mut Self;
            }
            impl AsRawFd for super::super::fs::File {
                fn as_raw_fd(&mut self) -> &mut Self {
                    self
                }
            }
        }
    }
    pub mod io {
        use super::super::{INTERRUPTED, Ordering};
        pub struct Error;
        #[derive(PartialEq)]
        pub enum ErrorKind {
            Interrupted,
            Other,
        }
        impl Error {
            pub fn last_os_error() -> Self {
                Error
            }
            pub fn kind(&self) -> ErrorKind {
                if INTERRUPTED.load(Ordering::Relaxed) { ErrorKind::Interrupted } else { ErrorKind::Other }
            }
        }
    }
}
mod libc {
    use super::{INTERRUPTED, Ordering, std::fs::File};
    pub unsafe fn read(file: &mut File, output: *mut u8, remaining: usize) -> isize {
        assert!(remaining == file.expected - file.read);
        let event = file.events.get(file.calls).copied().unwrap_or(0);
        file.calls += 1;
        if event >= 4 {
            INTERRUPTED.store(event == 4, Ordering::Relaxed);
            return -1;
        }
        let count = (event as usize).min(remaining);
        for i in 0..count {
            // SAFETY: the read contract provides remaining writable bytes.
            unsafe { output.add(i).write(file.bytes[file.read]) };
            file.read += 1;
        }
        count as isize
    }
}

include!("read_candidate.rs");

#[kani::proof]
#[kani::unwind(6)]
fn only_a_complete_candidate_read_is_published() {
    use self::std::fs::File;
    let events = kani::any::<[u8; 3]>().map(|n| n % 6);
    let bytes = kani::any();
    let expected = usize::from(kani::any::<u8>() & 3);
    let mut file = File { events, bytes, expected, calls: 0, read: 0 };
    let result = read_candidate_bytes(&mut file, expected);
    let mut delivered = 0;
    let mut calls = 0;
    for event in events.into_iter().chain([0]) {
        if delivered >= expected {
            break;
        }
        calls += 1;
        match event {
            0 | 5 => break,
            4 => {}
            n => delivered += usize::from(n),
        }
    }
    assert!(file.calls == calls);
    assert!(result.is_some() == (delivered >= expected));
    if let Some(data) = result {
        assert!(data.len() == expected);
        for i in 0..expected {
            assert!(data[i] == bytes[i]);
        }
    }
    kani::cover!(expected == 3 && events == [1, 1, 1], "three short reads");
    kani::cover!(expected == 3 && events == [1, 4, 2], "retry after a partial read");
    kani::cover!(expected == 2 && events == [1, 0, 1], "EOF leaves a short prefix");
    kani::cover!(expected == 2 && events == [1, 5, 1], "permanent error stops before final byte");
    kani::cover!(expected == 0 && calls == 0, "zero length");
}
