//! Exercise the byte-key lookup, including equal strings from unrelated
//! allocations, duplicate input ranges, invalid offsets and table growth.
use bald_wasm_replace_debug::strings::Strings;

fn boundaries() {
    let image = b"off\0alpha\0\xff\0\0alpha\0unfinished";
    let ranges = [(4, 15), (13, 6), (u64::MAX, 10), (1, u64::MAX)];
    let mut pool = Strings::new(image, ranges.into_iter());
    let start = image.len() as u64;
    assert_eq!(pool.place(b"alpha\0", 0), Some(4));
    assert_eq!(pool.place(b"!\xff\0", 1), Some(10));
    assert_eq!(pool.place(b"\0", 0), Some(12));
    assert_eq!(pool.place(b"alpha", 0), None);
    assert_eq!(pool.place(b"", 0), None);
    assert_eq!(pool.place(b"x\0", usize::MAX), None);
    assert_eq!(pool.place(b"off\0", 0), Some(start));
    assert_eq!(pool.place(image, 0), Some(start));
    assert_eq!(pool.place(b"unfinished\0", 0), Some(start + 4));
    assert_eq!(pool.place(b"unfinished\0trailing", 0), Some(start + 4));
    let (where_at, tail) = pool.finish();
    assert_eq!(where_at, start);
    assert_eq!(tail.as_slice(), b"off\0unfinished\0");
}

fn strings(count: usize) -> Vec<u8> {
    let mut buf = Vec::new();
    for i in 0..count {
        buf.push((i % 251 + 1) as u8);
        buf.push((i / 251 + 1) as u8);
        buf.push(0);
    }
    buf
}

fn main() {
    boundaries();
    let count = 8192usize;
    let first = count / 2;
    let image = strings(first);
    let chunk = strings(count);
    let again = strings(count);
    let mut pool = Strings::new(&image, [(0, image.len() as u64)].into_iter());
    for i in 0..count {
        let at = i * 3;
        assert_eq!(pool.place(&chunk, at), Some(at as u64));
    }
    for i in 0..count {
        let at = ((i * 1009) % count) * 3;
        assert_eq!(pool.place(&again, at), Some(at as u64));
    }
    let (start, tail) = pool.finish();
    assert_eq!(start, image.len() as u64);
    assert_eq!(tail.as_slice(), &chunk[image.len()..]);
    println!("debug strings unique={} lookups={} appended={}", count, count * 2, tail.len());
}
