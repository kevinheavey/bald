//! The driver checks the complete walk, including LLVM's error text and
//! offsets, on every iteration. Lengths keep all input bytes unambiguous.
use bald_llvm_yaml::walk::dump;
use std::hint::black_box;

fn string<'a>(bytes: &mut &'a [u8]) -> &'a str {
    let len = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
    let value = std::str::from_utf8(&bytes[4..4 + len]).unwrap();
    *bytes = &bytes[4 + len..];
    value
}

fn main() {
    let mut args = std::env::args().skip(1);
    let path = args.next().unwrap();
    let rounds = args.next().unwrap().parse::<usize>().unwrap();
    let input = std::fs::read(path.as_str()).unwrap();
    let mut remaining = input.as_slice();
    let mut cases = Vec::new();
    while !remaining.is_empty() {
        let yaml = string(&mut remaining);
        let reference = string(&mut remaining);
        cases.push((yaml, reference));
    }
    assert!(!cases.is_empty() && rounds > 0);
    let mut total = 0usize;
    for _ in 0..rounds {
        for (index, &(yaml, expected)) in cases.iter().enumerate() {
            let output = dump(black_box(yaml));
            assert!(output.as_str() == expected, "walk {} differs", index);
            total += output.len();
        }
    }
    println!("{} {}", cases.len(), total);
}
