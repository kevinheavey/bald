//! Relative relocations in address order.

use bald_elf_types::{Arch, RelocFormat};

/// Sort the relative records that lead a finished table, in the target's
/// byte order, by the address each relocates.
pub fn sort(par: &bald_par::Par, table: &mut [u8], arch: Arch) {
    match arch.reloc_format() {
        RelocFormat::Rel32 => records::<8, 4>(par, table, arch),
        RelocFormat::Rela32 => records::<12, 4>(par, table, arch),
        RelocFormat::Rel64 => records::<16, 8>(par, table, arch),
        RelocFormat::Rela64 => records::<24, 8>(par, table, arch),
    }
}

fn records<const N: usize, const WORD: usize>(par: &bald_par::Par, table: &mut [u8], arch: Arch) {
    let big = arch.big_endian();
    let word = |record: &[u8; N], at: usize| {
        let bytes = record[at..at + WORD].iter();
        let join = |value: u64, &byte: &u8| value << 8 | u64::from(byte);
        if big { bytes.fold(0, join) } else { bytes.rev().fold(0, join) }
    };
    let kind = |record: &[u8; N]| word(record, WORD) as u32 & if WORD == 4 { 255 } else { u32::MAX };
    let address = |record: &[u8; N]| word(record, 0);
    let relative = bald_elf_arch_dynamic::r_relative(arch);
    let records = table.as_chunks_mut::<N>().0;
    let count = records.iter().position(|record| kind(record) != relative).unwrap_or(records.len());
    let records = &mut records[..count];
    if !records.is_sorted_by_key(address) {
        bald_bucket_sort::stable_sort_slice_by_key(par, records, address, address);
    }
}

#[cfg(test)]
mod tests {
    use super::sort;
    use bald_elf_types::Arch;

    #[test]
    fn only_the_leading_relative_records_move() {
        for arch in [Arch::Aarch64, Arch::Aarch64Be] {
            // Address and type; the addend tells records of one address apart.
            let rows = |rows: [(u64, u64, u64); 6]| -> Vec<u8> {
                let words = rows.into_iter().flat_map(|(address, kind, addend)| [address, kind, addend]);
                words.flat_map(|word| if arch.big_endian() { word.to_be_bytes() } else { word.to_le_bytes() }).collect()
            };
            let mut table = rows([
                (0x300, 1027, 1),
                (0x18, 1027, 2),
                (0x300, 1027, 3),
                (0x20, 257, 4),
                (0x8, 1025, 5),
                (0, 1027, 6),
            ]);
            bald_test_support_par::par(|par| sort(par, &mut table, arch));
            let sorted =
                [(0x18, 1027, 2), (0x300, 1027, 1), (0x300, 1027, 3), (0x20, 257, 4), (0x8, 1025, 5), (0, 1027, 6)];
            assert_eq!(table, rows(sorted));
        }
    }
}
