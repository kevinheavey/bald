//! Check fixed output against Cargo and keep address-dependent values
//! inside each process. A copied RandomState must behave like its source.
use core::hash::{BuildHasher, Hasher};
use foldhash::fast::{FixedState, RandomState};

fn sample<B: BuildHasher>(state: &B, data: &[u8], salt: u64) -> (u64, u64) {
    let mut plain = state.build_hasher();
    plain.write(data);
    let mut split = state.build_hasher();
    split.write_u8(data.len() as u8);
    split.write_u32(0x12345678);
    split.write_u64(salt);
    split.write_usize(data.len());
    let middle = data.len() / 2;
    split.write(&data[..middle]);
    split.write(&data[middle..]);
    (plain.finish(), split.finish())
}

fn main() {
    let mut input = Vec::new();
    for i in 0..4104usize {
        input.push((i * 137 + i / 9) as u8);
    }
    let mut n = 0usize;
    for seed in [0u64, 1, 0x123456789abcdef0, u64::MAX] {
        let stable = FixedState::with_seed(seed);
        let local = RandomState::default();
        let again = local.clone();
        for offset in 0..8 {
            for size in 0..=4096 {
                if size > 129
                    && !matches!(
                        size,
                        191 | 192 | 193 | 255 | 256 | 257 | 511 | 512 | 513 | 1023 | 1024 | 1025 | 4095 | 4096
                    )
                {
                    continue;
                }
                let data = &input[offset..offset + size];
                let (a, b) = sample(&stable, data, seed);
                let x = sample(&local, data, seed);
                let y = sample(&again, data, seed);
                assert_eq!(x.0, y.0);
                assert_eq!(x.1, y.1);
                println!("{n} {a} {b}");
                n += 1;
            }
        }
    }
    assert_eq!(n, 4608);
}
