//! Generate deterministic comparisons without relying on the production decoder.
use bald_elf_relr::{encode, WordSize};
use std::fmt::Write;

fn csv(numbers: impl IntoIterator<Item = u64>) -> String {
    let mut result = String::new();
    for (i, n) in numbers.into_iter().enumerate() {
        if i != 0 {
            result.push(',');
        }
        write!(result, "{n}").unwrap();
    }
    result
}

fn compare(width: u64, mut input: Vec<u64>) {
    let raw = csv(input.iter().copied());
    let size = if width == 4 { WordSize::Four } else { WordSize::Eight };
    let words = encode(&mut input, size);
    let bytes = |big| {
        csv(words.iter().flat_map(|word| {
            (0..width).map(move |i| {
                let shift = if big { width - i - 1 } else { i };
                (word >> (8 * shift)) & 255
            })
        }))
    };
    println!("{width}|{raw}|{}|{}", bytes(false), bytes(true));
}

fn main() {
    for w in [4, 8] {
        let high = if w == 4 { u64::from(u32::MAX) } else { u64::MAX };
        let slots = 8 * w - 1;
        compare(w, vec![]);
        compare(w, (0..=4 * slots).rev().map(|n| high - 1 - w * n).collect());
        for bit in 1..=slots {
            let b = w * bit;
            for low in [0, 2, high - 1 - w * (2 * slots + 1)] {
                compare(w, vec![low + b, low, low + b, low + b + slots * w, low + b + slots * w + 2]);
            }
        }
        // A duplicate run at each position in a pair, including a
        // transition through the last representable even address.
        for count in [1, 2, 3, 31, 32, 63, 64, 511, 512] {
            for base in [2, high - 1 - w * (slots + 2)] {
                let mut sites = vec![base; count];
                sites.push(base + w);
                sites.extend(std::iter::repeat_n(base + 2 * w, count));
                sites.extend([base + slots * w, base + (slots + 1) * w, base + (slots + 1) * w + 2]);
                sites.reverse();
                compare(w, sites);
            }
        }
        // Mixed duplicates, residue changes, gaps and both boundaries
        // of the next window, in a reproducibly scrambled order.
        for seed in 1..=64u64 {
            let mut rng = seed;
            let mut draw = || {
                rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
                rng >> 32
            };
            let steps = [0, 0, 2, w, w, 2 * w, slots * w, (slots + 1) * w];
            let mut site = 0;
            let mut sites = Vec::new();
            for _ in 0..96 {
                site += steps[draw() as usize % steps.len()];
                sites.push(site);
            }
            if seed % 2 == 0 {
                for x in &mut sites {
                    *x = high - 1 - *x;
                }
            }
            for i in (1..sites.len()).rev() {
                sites.swap(i, draw() as usize % (i + 1));
            }
            compare(w, sites);
        }
        // Every ordered triple over both sides of two window boundaries.
        let points = [0, 2, w, (slots - 1) * w, slots * w, slots * w + 2, (slots + 1) * w, 2 * slots * w, high - 1];
        for a in points {
            for b in points {
                for c in points {
                    compare(w, vec![a, b, c]);
                }
            }
        }
    }
}
