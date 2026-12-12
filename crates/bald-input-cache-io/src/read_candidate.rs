#[cfg(unix)]
fn read_candidate_bytes(file: &mut std::fs::File, expected: usize) -> Option<Vec<u8>> {
    use std::os::fd::AsRawFd;
    let mut data = Vec::<u8>::with_capacity(expected);
    while data.len() < expected {
        let remaining = expected - data.len();
        let spare = &mut data.spare_capacity_mut()[..remaining];
        // SAFETY: spare is writable, uninitialized capacity owned by data.
        // read initializes only the prefix whose length it returns.
        let count = unsafe { libc::read(file.as_raw_fd(), spare.as_mut_ptr().cast(), spare.len()) };
        if count < 0 {
            if std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return None;
        }
        let count = count as usize;
        if count == 0 || count > remaining {
            return None;
        }
        // SAFETY: the old prefix and exactly count new bytes are initialized;
        // count <= remaining bounds the new length by expected and capacity.
        unsafe { data.set_len(data.len() + count) };
    }
    Some(data)
}
