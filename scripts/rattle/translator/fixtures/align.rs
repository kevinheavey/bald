//! Compare checked ELF alignment, rejected inputs and little-endian output.
use bald_arithmetic::checked_align_up;
fn main() {
    let mut table = Vec::new();
    for value in [0u64, 1, 31, 4095, 4096, u64::MAX - 1, u64::MAX] {
        for alignment in [0u64, 1, 3, 4, 4096, 1 << 63] {
            match checked_align_up(value, alignment) {
                Some(result) => table.extend_from_slice(&result.to_le_bytes()),
                None => eprintln!("rejected {value} {alignment}"),
            }
        }
    }
    std::fs::write("aligned.bin", &table[..]).unwrap();
}
