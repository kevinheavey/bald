//! Shared driver for native Rust and translated Rattle. Emit all observations.
use bald_elf_relr::{WordSize, encode, encode_auth};

// Observe both the in-place result (including multiplicities) and the
// precise encoding. A decoder alone could miss a changed bitmap strategy.
fn observe(mode: u64, mut addresses: Vec<u64>) {
    let words = match mode {
        0 => encode(&mut addresses, WordSize::Four),
        1 => encode(&mut addresses, WordSize::Eight),
        _ => encode_auth(&mut addresses),
    };
    println!("{:?} {:?}", addresses, words);
}

fn main() {
    let mut state = 1u64;
    for mode in 0..3 {
        let width = if mode == 0 { 4u64 } else { 8 };
        for case in 0..256 {
            let mut addresses = Vec::new();
            let base = if case % 2 == 0 {
                0
            } else if width == 4 {
                0xfff00000
            } else {
                0xfffffffffff00000
            };
            for i in 0..case {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                let step = match case % 5 {
                    0 => i,
                    1 => (state >> 32) % 128,
                    2 => (state >> 32) % 65536,
                    3 => i * (width * 8 - 1),
                    _ => i / 3,
                };
                let offset = if mode == 2 { (state % 4) * 2 } else { 0 };
                addresses.push(base + step * width + offset);
            }
            observe(mode, addresses);
        }
        let last = if mode == 0 { 0xffff_fffeu64 } else { u64::MAX - 1 };
        let slots = width * 8 - 1;
        // Both ends of the address space, every even residue, every bit
        // in the first bitmap and the first slots of the following bitmap.
        for shift in [0, 2, 4, 6] {
            for index in 1..=slots + 2 {
                let delta = index * width;
                let high = last - shift;
                observe(mode, vec![high, high - delta, high, high - delta, 0, shift]);
                observe(mode, vec![shift + delta, shift, shift + delta, shift + 2, shift + width]);
            }
        }
        // Full bitmaps and repeated sites on both sides of a flush.
        let mut dense = Vec::new();
        for i in 0..=(2 * slots + 1) {
            dense.push(last - i * width);
            dense.push(last - i * width);
        }
        observe(mode, dense);
        observe(mode, vec![last, last]);
        observe(mode, vec![last, 0, last - 2, last - width, 0, last - width - 2]);
    }
}
