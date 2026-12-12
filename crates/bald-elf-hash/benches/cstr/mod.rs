//! Hash batches of bounded C strings; fixtures and fingerprinting are untimed.
use std::{hint::black_box, time::Instant};

pub fn run(hash: impl Fn(&[u8]) -> u32) {
    let args: Vec<_> = std::env::args().filter(|arg| arg != "--bench").collect();
    let case = args.get(1).map(String::as_str).unwrap_or("24");
    let iterations: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(500);
    let offset = |i: usize| if case == "unaligned" { i % 8 } else { 0 };
    let suffix = if matches!(case, "empty" | "unterminated") { 0 } else { 65 };
    let storage: Vec<Vec<u8>> = (0..4096)
        .map(|i| {
            let length = match case {
                "mixed" => [0, 1, 3, 5, 6, 8, 11, 17, 24, 64, 128, 256][i % 12],
                "unterminated" => 96,
                "unaligned" => 24,
                "empty" => 0,
                _ => case.parse().unwrap(),
            };
            let prefix = offset(i);
            let mut bytes = vec![0x5a; prefix + length + suffix];
            for j in 0..length {
                bytes[prefix + j] = ((i * 73 + j * 19) % 63 + 64) as u8;
            }
            if suffix != 0 {
                bytes[prefix + length] = 0;
            }
            bytes
        })
        .collect();
    let names: Vec<&[u8]> = storage.iter().enumerate().map(|(i, bytes)| &bytes[offset(i)..]).collect();
    let fingerprint =
        names.iter().fold(0u64, |h, name| h.wrapping_mul(0x100000001b3).wrapping_add(u64::from(hash(name))));
    for name in &names {
        black_box(hash(black_box(name)));
    }
    let start = Instant::now();
    for _ in 0..iterations {
        for name in &names {
            black_box(hash(black_box(name)));
        }
    }
    println!("{{\"ns\":{},\"names\":4096,\"fingerprint\":{fingerprint}}}", start.elapsed().as_nanos());
}
