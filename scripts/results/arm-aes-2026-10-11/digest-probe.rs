use bald_output_patch::{digest_chunk_partial, digest_chunk_scalar};
use std::{hint::black_box, time::Instant};
fn main() {
    println!(
        "hardware_aes={}",
        std::arch::is_aarch64_feature_detected!("aes")
    );
    for len in [0, 1, 15, 16, 127, 128, 129, 1024, 65536, 1048576] {
        let data: Vec<u8> = (0..len).map(|i| (i as u8).wrapping_mul(37)).collect();
        let iterations = (16 * 1048576 / len.max(1)).clamp(16, 100000);
        let mut scalar = Vec::new();
        let mut hardware = Vec::new();
        for round in 0..8 {
            for arm in if round % 2 == 0 { [0, 1] } else { [1, 0] } {
                let start = Instant::now();
                for ci in 0..iterations {
                    let bytes = black_box(data.as_slice());
                    let index = black_box(ci);
                    black_box(if arm == 0 {
                        digest_chunk_scalar(index, bytes)
                    } else {
                        digest_chunk_partial(index, bytes)
                    });
                }
                let ns = start.elapsed().as_nanos() as f64 / iterations as f64;
                if arm == 0 {
                    scalar.push(ns);
                } else {
                    hardware.push(ns);
                }
            }
        }
        println!("{len}: scalar_ns={scalar:?}, hardware_ns={hardware:?}");
    }
}
