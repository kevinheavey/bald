//! Compare the three checked builds on the same alignment boundaries.
mod compat;
mod native;
mod plain;

fn main() {
    let mut cases = 0usize;
    let mut plain_errors = 0usize;
    let mut compat_errors = 0usize;
    let mut native_errors = 0usize;
    for bit in 0..64 {
        let power = 1u64 << bit;
        for alignment in [power - 1, power, power + 1] {
            for value in [0, 1, power - 1, power, power + 1, 0x8000_0000_0000_0000, u64::MAX - 1, u64::MAX] {
                let expected =
                    if alignment == 0 || alignment & (alignment - 1) != 0 { None } else { Some(value % alignment) };
                cases += 1;
                if plain::checked_offset(alignment, value) != expected {
                    plain_errors += 1;
                }
                if compat::checked_offset(alignment, value) != expected {
                    compat_errors += 1;
                }
                if native::checked_offset(alignment, value) != expected {
                    native_errors += 1;
                }
            }
        }
    }
    println!("{cases} {plain_errors} {compat_errors} {native_errors}");
}
