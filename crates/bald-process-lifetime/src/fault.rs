//! What a fault on a mapped file (SIGBUS) says of the file.
//! Everything here is async-signal-safe.

use nix::libc;

/// Report the fault on a file's mapping that `info` tells of, and end the process. An
/// input that another process cut short faults past its new end; so does a
/// store to an output that got no room, though there may be room again by now.
/// Return if the caller already has its output, or for any other address.
#[cold]
pub fn fail(info: &libc::siginfo_t) {
    // A positive code says that the kernel itself sent the signal.
    if info.si_signo != libc::SIGBUS || info.si_code <= 0 || crate::unix::outlived() {
        return;
    }
    // SAFETY: such a signal has the address that faulted.
    let address = unsafe { info.si_addr() }.addr();
    let mut line = [0; 4096 + 128];
    let Some(line) = line_of(address, &mut line) else { return };
    let Some((written, path)) = mapped_file(line) else { return };
    let parts: [&[u8]; 3] = if written {
        [b"cannot write an output file: its file system had no room, or failed", b"", b""]
    } else {
        [path, b": ", b"another process cut the file short while the link was reading it"]
    };
    for part in [&b"bald: error[environment]: "[..]].into_iter().chain(parts).chain([&b"\n"[..]]) {
        // SAFETY: writes an initialized buffer to standard error.
        unsafe { libc::write(libc::STDERR_FILENO, part.as_ptr().cast(), part.len()) };
    }
    crate::unix::exit_now(1)
}

/// The line of `/proc/self/maps` for the mapping at `address`, read into
/// `line`; one longer than that is cut.
fn line_of(address: usize, line: &mut [u8]) -> Option<&[u8]> {
    let mut chunk = [0u8; 4096];
    let mut len = 0;
    // SAFETY: the path is NUL-terminated, the buffer outlives the calls, and
    // the descriptor is this function's own.
    unsafe {
        let maps = libc::open(c"/proc/self/maps".as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC);
        if maps < 0 {
            return None;
        }
        let found = 'read: loop {
            let Ok(count @ 1..) = usize::try_from(libc::read(maps, chunk.as_mut_ptr().cast(), chunk.len())) else {
                break false;
            };
            for &byte in chunk.iter().take(count) {
                if byte != b'\n' {
                    if let Some(place) = line.get_mut(len) {
                        *place = byte;
                        len += 1;
                    }
                } else if line.get(..len).and_then(range).is_some_and(|range| range.contains(&address)) {
                    break 'read true;
                } else {
                    len = 0;
                }
            }
        };
        libc::close(maps);
        found.then(|| line.get(..len)).flatten()
    }
}

fn range(line: &[u8]) -> Option<std::ops::Range<usize>> {
    let mut ends = line.split(|&byte| byte == b' ').next()?.split(|&byte| byte == b'-');
    let mut end = || usize::from_str_radix(std::str::from_utf8(ends.next()?).ok()?, 16).ok();
    Some(end()?..end()?)
}

/// Whether the mapping's stores reach its file, and the file's path.
fn mapped_file(line: &[u8]) -> Option<(bool, &[u8])> {
    let permissions = line.split(|&byte| byte == b' ').nth(1)?;
    let path = line.get(line.iter().position(|&byte| byte == b'/')?..)?;
    Some((matches!(permissions, [_, b'w', _, b's']), path))
}

#[cfg(test)]
mod tests {
    use super::{line_of, mapped_file, range};

    #[test]
    fn a_line_tells_the_range_the_file_and_whether_it_is_written() {
        let input = b"7f00000000-7f00002000 r--p 00001000 fe:00 1234                     /a dir/x.o";
        assert_eq!(range(input), Some(0x7f_0000_0000..0x7f_0000_2000));
        assert_eq!(mapped_file(input), Some((false, &b"/a dir/x.o"[..])));
        let output = b"10000-20000 rw-s 00000000 fe:00 9   /out";
        assert_eq!(mapped_file(output), Some((true, &b"/out"[..])));
        assert_eq!(mapped_file(b"10000-20000 rw-p 00000000 fe:00 9   /copied"), Some((false, &b"/copied"[..])));
        assert_eq!(mapped_file(b"10000-20000 rw-p 00000000 00:00 0   [heap]"), None);
        assert_eq!(mapped_file(b"10000-20000 rw-p 00000000 00:00 0 "), None);
    }

    #[test]
    fn this_code_is_mapped_from_the_test_program() {
        let mut line = [0; 4096 + 128];
        let line = line_of(line_of as *const () as usize, &mut line).unwrap();
        let program = std::env::current_exe().unwrap();
        assert_eq!(mapped_file(line).unwrap().1, program.as_os_str().as_encoded_bytes());
        assert_eq!(line_of(0, &mut [0; 200]), None);
    }
}
