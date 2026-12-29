//! XXH3 as twox-hash has it.
use std::hash::Hasher;
use twox_hash::{XxHash3_64, XxHash3_128};

/// What twox-hash gives for all of `wide_hashes`.
const WIDE: u128 = 235591050070088327045079125856480035400;

#[test]
fn wide_hashes() {
    let bytes: Vec<u8> = (0..5000u32).map(|i| (i * 7 + i / 256) as u8).collect();
    // A length on each side of every limit in the code.
    let mut lens: Vec<usize> = (0..=260).collect();
    lens.extend([319, 320, 321, 1023, 1024, 1025, 1087, 1088, 1089, 2047, 2048, 2049, 4999, 5000]);
    let mut total = 0u128;
    let mut add = |hash: u128| total = (total << 5 | total >> 123) ^ hash;
    for len in lens {
        for seed in [0, 1, 0x5045_5052_0000_0007, u64::MAX] {
            add(XxHash3_128::oneshot_with_seed(seed, &bytes[..len]));
        }
        add(XxHash3_128::oneshot(&bytes[5000 - len..]));
    }
    assert_eq!(total, WIDE);
}

/// What twox-hash gives for all of `short_hashes`.
const SHORT: u64 = 12130412469065048751;

#[test]
fn short_hashes() {
    let bytes: Vec<u8> = (0..1100u32).map(|i| (i * 7 + i / 256) as u8).collect();
    let mut total = 0u64;
    let mut add = |hash: u64| total = total.rotate_left(5) ^ hash;
    for len in (0..=260).chain([1023, 1024, 1025, 1100]) {
        for seed in [0, 1, 0x5045_5052_0000_0007, u64::MAX] {
            add(XxHash3_64::oneshot_with_seed(seed, &bytes[..len]));
        }
        add(XxHash3_64::oneshot(&bytes[1100 - len..]));
    }
    assert_eq!(total, SHORT);
}

#[test]
fn hashes_in_parts() {
    let mut whole = XxHash3_128::new();
    let mut short = XxHash3_64::with_seed(7);
    assert_eq!((whole.finish_128(), short.finish()), (XxHash3_128::oneshot(b""), XxHash3_64::oneshot_with_seed(7, b"")));
    for part in [&b"ab"[..], b"", b"cde"] {
        whole.write(part);
        short.write(part);
    }
    assert_eq!((whole.finish_128(), short.finish()), (XxHash3_128::oneshot(b"abcde"), XxHash3_64::oneshot_with_seed(7, b"abcde")));
    short.write(&7u64.to_le_bytes());
    assert_ne!(short.finish(), XxHash3_64::oneshot_with_seed(7, b"abcde"));
}

/// As Bald hashes names.
fn name_hash(name: &[u8]) -> u128 {
    XxHash3_128::oneshot_with_seed_and_secret(9, &[], name)
        .unwrap_or_else(|_| XxHash3_128::oneshot_with_seed(9, name))
}

#[test]
fn hashes_without_a_secret() {
    let name = [b'n'; 300];
    for len in [0, 3, 240, 241, 300] {
        assert_eq!(name_hash(&name[..len]), XxHash3_128::oneshot_with_seed(9, &name[..len]));
        assert_eq!(XxHash3_128::oneshot_with_seed_and_secret(9, &[], &name[..len]).is_ok(), len <= 240);
    }
}
