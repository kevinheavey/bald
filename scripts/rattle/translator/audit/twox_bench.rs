//! Compare repeated unaligned reads of the same data through the two
//! entry points used in Bald's cache checker.
use std::hint::black_box;
use twox_hash::XxHash3_128;
use twox_hash::xxhash3_128::{RawHasher, SecretBuffer};

#[inline(never)]
fn direct(data: &[u8], rounds: usize) -> u128 {
    let mut sum = 0u128;
    for _ in 0..rounds {
        let value = XxHash3_128::oneshot(black_box(data));
        sum = sum.wrapping_add(black_box(value));
    }
    sum
}

#[inline(never)]
fn streaming(data: &[u8], rounds: usize) -> u128 {
    let mut sum = 0u128;
    for _ in 0..rounds {
        let bytes = black_box(data);
        let mut state = RawHasher::new(SecretBuffer::default());
        let split = bytes.len() / 2 - 8;
        state.write(&bytes[..split]);
        state.write(&bytes[split..split + 16]);
        state.write(&bytes[split + 16..]);
        sum = sum.wrapping_add(black_box(state.finish_128()));
    }
    sum
}

fn main() {
    let arg = |i| std::env::args().nth(i).unwrap().parse::<usize>().unwrap();
    let size = arg(2);
    let rounds = arg(3);
    let buffer: Vec<u8> = (0..size + 7).map(|i| (i * 37 + i / 13 + 27) as u8).collect();
    let data = &buffer[7..];
    let sum = match arg(1) {
        0 => direct(data, rounds),
        1 => streaming(data, rounds),
        _ => panic!(),
    };
    println!("{sum}");
}
