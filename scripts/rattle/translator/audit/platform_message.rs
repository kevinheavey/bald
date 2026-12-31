// The plugin protocol supplies eight native words. %lu and %lx consume
// those words as unsigned long on this target, including the stack arguments.
use bald_lto_abi::{MessageWords, format_message};
use std::hint::black_box;

const FIELDS: &[u8] = b"%lu/%016lx/%lu/%lu/%lu/%lu/%lu/%lu/%%\0";
const LONG: &[u8] = b"%04096lu\0";

fn values(n: usize) -> MessageWords {
    [n, !n, n ^ (1 << 63), n + 10, n + 11, n + 12, n + 13, n + 14]
}

fn render(pattern: &[u8], words: MessageWords) -> String {
    // SAFETY: every format in this driver is terminated, with at most
    // eight unsigned long conversions and no other arguments.
    unsafe { format_message(pattern.as_ptr().cast(), words) }
}

fn main() {
    if let Some(rounds) = std::env::args().nth(1) {
        let rounds = rounds.parse::<usize>().unwrap();
        let format = if std::env::args().nth(2).is_some() { LONG } else { FIELDS };
        let mut bytes = 0;
        for n in 0..rounds {
            bytes += black_box(render(black_box(format), values(n))).len();
        }
        println!("{bytes}");
        return;
    }
    println!("{}", render(b"\0", values(0)));
    println!("{}", render(b"linker: 100%%\0", values(0)));
    for n in 0..1024 {
        println!("{}", render(FIELDS, values(n)));
    }
    for width in [1usize, 15, 254, 255, 256, 257, 258, 511, 512, 4096, 65535] {
        let pattern = format!("%0{width}lu\0");
        println!("{}", render(pattern.as_bytes(), values(7)));
    }
}
