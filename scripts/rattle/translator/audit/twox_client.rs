//! Differential inputs for Cargo's selected non-cryptographic checksums.
use std::hash::Hasher;
use twox_hash::xxhash3_128::{RawHasher, SecretBuffer};
use twox_hash::{XxHash3_64 as Word, XxHash3_128 as Wide, XxHash64 as Legacy};

fn check(data: &[u8], start: usize, n: usize, seed: u64) {
    let input = &data[start..start + n];
    let a = Word::oneshot_with_seed(seed, input);
    let b = Wide::oneshot_with_seed(seed, input);
    let old = Legacy::oneshot(seed, input);
    let w = Word::oneshot(input);
    let z = Wide::oneshot(input);
    let v = Word::oneshot_with_secret(&data[351..517], input).unwrap();
    let big = Wide::oneshot_with_secret(&data[311..499], input).unwrap();
    let mut x = Word::with_seed(seed);
    let mut y = Wide::with_seed(seed);
    let mut h = Legacy::with_seed(seed);
    let mut raw = RawHasher::new(SecretBuffer::default());
    for chunk in input.chunks(1 + n % 238) {
        x.write(chunk);
        y.write(chunk);
        h.write(chunk);
        raw.write(chunk);
    }
    assert_eq!(x.finish(), a);
    assert_eq!(y.finish_128(), b);
    assert_eq!(h.finish(), old);
    assert_eq!(raw.finish_128(), z);
    raw.write(&[]);
    assert_eq!(raw.finish_128(), z);
    println!("{start} {n} {old} {w} {z} {v} {big} {a} {b}");
}

fn secrets(data: &[u8], seed: u64) {
    for len in 0..=260usize {
        let bytes = &data[13..13 + len];
        for n in [17usize, 240, 241, 4096] {
            let input = &data[33..33 + n];
            let w = Word::oneshot_with_secret(bytes, input);
            let z = Wide::oneshot_with_secret(bytes, input);
            let a = Word::oneshot_with_seed_and_secret(seed, bytes, input);
            let b = Wide::oneshot_with_seed_and_secret(seed, bytes, input);
            assert_eq!(w.is_ok(), len >= 136);
            assert_eq!(z.is_ok(), len >= 136);
            assert_eq!(a.is_ok(), n <= 240 || len >= 136);
            assert_eq!(b.is_ok(), n <= 240 || len >= 136);
            let x = w.unwrap_or(0);
            let y = z.unwrap_or(0);
            let u = a.unwrap_or(0);
            let v = b.unwrap_or(0);
            println!("{len} {n} {x} {y} {u} {v}");
        }
    }
}

fn main() {
    let mut data = [0u8; 8400];
    for i in 0..data.len() {
        data[i] = (i * 37 + i / 13 + 27) as u8;
    }
    let seed = core::hint::black_box(0x1200_fefe_a5cb_2834u64);
    for n in (0..=520).chain([1023, 1024, 1025, 2047, 2048, 2049, 4097, 4608]) {
        check(&data, n % 32, n, seed);
    }
    for offset in 0..32usize {
        let seed = if offset % 2 == 0 { 0 } else { u64::MAX };
        for n in [3usize, 4, 16, 17, 240, 241, 255, 256, 257, 512, 1023, 1024, 1025, 2051, 8193] {
            check(&data, offset, n, seed);
        }
    }
    secrets(&data, seed);
}
