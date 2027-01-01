// Rust 1.100's default_read_to_end with no size hint, for
// Take<StreamingDecoder<&mut &[u8], FrameDecoder>> on x86-64 Linux.
// The decoder inherits Read::read_buf and initializes the offered slice.
// Take forwards at most its limit and never calls the decoder at EOF.
fn __codec_append<R: ::std::io::Read>(
    mut reader: ::std::io::Take<R>,
    out: &mut ::std::vec::Vec<u8>,
) -> ::std::io::Result<usize> {
    use ::std::io::{ErrorKind, Read};
    let start = out.len();
    let first = out.capacity();
    let mut init = start;
    let mut maximum = 8192usize;
    loop {
        let n = out.len();
        match __codec_space(out.capacity() - n, out.capacity() == first) {
            1 => {
                let mut probe = [0; 32];
                match reader.read(&mut probe) {
                    Ok(0) => return Ok(n - start),
                    Ok(k) => out.extend_from_slice(&probe[..k]),
                    Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
                init = out.len();
                continue;
            }
            2 => {
                out.try_reserve(32)?;
                init = n;
            }
            _ => {}
        }
        let count = __codec_room(out.capacity() - n, init - n, maximum);
        // Read into the vector itself. Make the spare bytes safe to pass
        // as a slice, and leave only the previous prefix on error.
        init = n + count;
        out.resize(init, 0);
        let result = loop {
            match reader.read(&mut out[n..]) {
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                other => break other,
            }
        };
        match result {
            Ok(k) => {
                out.truncate(n + k);
                if k == 0 {
                    return Ok(n - start);
                }
                maximum = __codec_ceiling(maximum, k);
            }
            Err(e) => {
                out.truncate(n);
                return Err(e);
            }
        }
    }
}

// 0 use spare capacity, 1 probe a possible exact fit, 2 reserve.
fn __codec_space(spare: usize, initial: bool) -> u8 {
    if spare >= 32 { 0 } else if initial { 1 } else { 2 }
}

fn __codec_room(spare: usize, kept: usize, maximum: usize) -> usize {
    if kept > 32 { kept } else { maximum.min(spare) }
}

fn __codec_ceiling(maximum: usize, got: usize) -> usize {
    if got == maximum { maximum.saturating_mul(2) } else { maximum }
}
