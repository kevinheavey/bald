//! Identical call loops for throughput comparisons. The runner appends
//! the export parser from the Bald checkout.
use memchr::memmem::Finder;
use std::hint::black_box;

#[inline(never)]
fn export(data: &[u8], count: usize) -> usize {
    let mut sum = 0;
    for _ in 0..count {
        let target = coff_local_export_target(black_box(data)).unwrap();
        sum += black_box(target.len());
    }
    sum
}

#[inline(never)]
fn bytes(data: &[u8], count: usize, multi: bool) -> usize {
    let mut sum = 0;
    for _ in 0..count {
        let hay = black_box(data);
        let result = if multi { memchr::memchr3(0xFD, 0xFE, 0xFF, hay) } else { memchr::memchr(0xFF, hay) };
        sum += black_box(result.unwrap());
    }
    sum
}

#[inline(never)]
fn prepared(data: &[u8], count: usize, pattern: &[u8]) -> usize {
    let needle = black_box::<&[u8]>(pattern);
    let search = Finder::new(needle);
    let mut sum = 0;
    for _ in 0..count {
        let pos = search.find(black_box(data)).unwrap();
        sum += black_box(pos);
    }
    sum
}

#[inline(never)]
fn setup(data: &[u8], count: usize, pattern: &[u8]) -> usize {
    let mut sum = 0;
    for _ in 0..count {
        let needle = black_box::<&[u8]>(pattern);
        let search = Finder::new(needle);
        let pos = search.find(black_box(data)).unwrap();
        sum += black_box(pos);
    }
    sum
}

fn main() {
    let arg = |i| std::env::args().nth(i).unwrap().parse::<usize>().unwrap();
    let which = arg(1);
    let size = arg(2);
    let rounds = arg(3);
    let pattern: &[u8] = if which >= 5 { b"abcdefghijabcdefghijabcdefghijabcdefghij" } else { b"abcdefgh" };
    let mut buffer = vec![b'Q'; size + 9];
    let data = &mut buffer[9..];
    if which == 1 || which == 2 {
        data[size - 1] = 0xFF;
    } else if which >= 3 {
        data[size - pattern.len()..].copy_from_slice(pattern);
    }
    let total = match which {
        0 => export(b"ExportName=target_name,DATA", rounds),
        1 | 2 => bytes(data, rounds, which == 2),
        3 | 5 => prepared(data, rounds, pattern),
        4 | 6 => setup(data, rounds, pattern),
        _ => panic!(),
    };
    println!("{total}");
}
