// The blocked function is extracted verbatim from bald-elf at measurement time.
use std::{hint::black_box, time::Instant};
#[inline(never)]
pub fn gnu_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 5381;
    let (groups, tail) = name.as_chunks::<4>();
    for &[a, b, c, d] in groups {
        // The same DJB polynomial, with four independent byte terms per
        // recurrence instead of four dependent updates to h. Arithmetic is
        // modulo 2^32, including for non-ASCII symbol names.
        let first = u32::from(a) * 33 + u32::from(b);
        let second = u32::from(c) * 33 + u32::from(d);
        h = h
            .wrapping_mul(1_185_921)
            .wrapping_add(first * 1_089 + second);
    }
    for &b in tail {
        h = h.wrapping_mul(33).wrapping_add(b as u32);
    }
    h
}
#[inline(never)]
fn scalar(name: &[u8]) -> u32 {
    name.iter().fold(5381u32, |h, &b| h.wrapping_mul(33).wrapping_add(b as u32))
}
fn main() {
    println!("length,trial,variant,nanoseconds");
    for len in [3usize, 8, 24, 64, 256] {
        let names: Vec<Vec<u8>> = (0..256).map(|i| (0..len).map(|j| ((i + j * 13) % 256) as u8).collect()).collect();
        for trial in 0..10 {
            for index in 0..2 {
                let blocked = (index + trial) % 2 == 0;
                let function: fn(&[u8]) -> u32 = if blocked { gnu_hash } else { scalar };
                let start = Instant::now();
                for _ in 0..4000 {
                    for name in &names { black_box(function(black_box(name))); }
                }
                println!("{len},{trial},{},{elapsed}", if blocked { "blocked" } else { "scalar" }, elapsed=start.elapsed().as_nanos());
            }
        }
    }
}
