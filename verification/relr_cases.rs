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
