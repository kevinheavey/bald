//! Exercise the exact PE section-key number appender supplied by the audit.

fn main() {
    let mut key = Vec::with_capacity(32);
    let mut result = Vec::new();
    let mut buffer = itoa::Buffer::new();
    for n in 0usize..65536 {
        key.clear();
        key.push(b'k');
        let original = key.as_ptr();
        append_number(&mut key, b"\0#", n);
        assert!(original == key.as_ptr());
        result.extend_from_slice(&key);
        result.push(b' ');
        result.extend_from_slice(buffer.format(n as u16).as_bytes());
        result.push(b' ');
        result.extend_from_slice(buffer.format((n as i32 - 32768) as i16).as_bytes());
        result.push(b'\n');
    }
    for n in [usize::MAX, usize::MAX - 1, 0, 1, 9, 10, 99, 100, 9999, 10000, 99999999, 100000000] {
        // Start with a full key so the combined reservation must grow it.
        let mut key = Vec::with_capacity(4);
        key.extend_from_slice(b".ref");
        append_number(&mut key, b"\0ndx=", n);
        result.extend_from_slice(&key);
        result.push(b'\n');
    }
    for n in [i128::MIN, i128::MAX, -1, 0, 1] {
        result.extend_from_slice(buffer.format(n).as_bytes());
        result.push(b'\n');
    }
    for n in [u128::MAX, 9999999999999999999, 10000000000000000000] {
        result.extend_from_slice(buffer.format(n).as_bytes());
        result.push(b'\n');
    }
    print!("{}", std::str::from_utf8(&result).unwrap());
}
