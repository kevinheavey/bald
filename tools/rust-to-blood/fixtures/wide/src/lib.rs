//! twox-hash's 128-bit XXH3.
use twox_hash::XxHash3_128;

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
