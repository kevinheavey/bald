// This check covers the channel and descriptor handoff in bald-lto-process.
// The Rust build uses the original function, including both conversions.
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, OwnedFd};
#[cfg(control)]
use std::os::unix::net::UnixStream;

#[cfg(not(control))]
use std::os::fd::FromRawFd;

#[cfg(not(control))]
fn channel() -> io::Result<(File, File)> {
    let mut out = [0u8; 8];
    // Linux x86-64 uses AF_UNIX and SOCK_STREAM | SOCK_CLOEXEC.
    let status = std::os::linux::socketpair(1, 0x80001, 0, &mut out);
    if status < 0 {
        return Err(io::Error::from_raw_os_error((-status) as i32));
    }
    assert_eq!(status, 0);
    let a = i32::from_ne_bytes(out[0..4].try_into().unwrap());
    let b = i32::from_ne_bytes(out[4..8].try_into().unwrap());
    assert!(a >= 0 && b >= 0 && a != b);
    // SAFETY: A successful socketpair returns two fresh descriptors. Adopt each exactly once.
    Ok((File::from(unsafe { OwnedFd::from_raw_fd(a) }), File::from(unsafe { OwnedFd::from_raw_fd(b) })))
}

#[cfg(control)]
fn channel() -> io::Result<(File, File)> {
    let (parent, worker) = UnixStream::pair()?;
    Ok((File::from(OwnedFd::from(parent)), File::from(OwnedFd::from(worker))))
}

#[cfg(control)]
fn flags(fd: i32) -> i32 {
    unsafe extern "C" {
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    }
    // SAFETY: F_GETFD takes no third argument and accepts an invalid descriptor.
    let status = unsafe { fcntl(fd, 1) };
    if status < 0 { -io::Error::last_os_error().raw_os_error().unwrap() } else { status }
}

#[cfg(not(control))]
fn flags(fd: i32) -> i32 {
    std::os::linux::fcntl_getfd(fd as u32, 1) as i32
}

fn main() {
    let (mut x, mut y) = match channel() {
        Ok(pair) => pair,
        Err(e) => {
            println!("error {}", e.raw_os_error().unwrap());
            return;
        }
    };
    let a = x.as_raw_fd();
    let b = y.as_raw_fd();
    assert_eq!(flags(a), 1);
    assert_eq!(flags(b), 1);
    x.write_all(&[42, 0, 255]).unwrap();
    let mut bytes = [0u8; 3];
    y.read_exact(&mut bytes).unwrap();
    assert_eq!(bytes, [42, 0, 255]);
    y.write_all(&[2, 17, 5]).unwrap();
    x.read_exact(&mut bytes).unwrap();
    assert_eq!(bytes, [2, 17, 5]);
    drop(x);
    assert_eq!(flags(a), -9);
    assert_eq!(y.read(&mut bytes).unwrap(), 0);
    drop(y);
    assert_eq!(flags(b), -9);
    println!("pair ok");
}
