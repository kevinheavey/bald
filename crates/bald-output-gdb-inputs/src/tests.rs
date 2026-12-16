use super::find;
use bald_elf_abi::Rela;
use bald_reloc_records::{CompactRela, Relocations};

fn fields(row: Rela) -> (u64, u64, i64) {
    (row.r_offset, row.r_info, row.r_addend)
}

#[test]
fn lookup_preserves_first_matches_gaps_and_duplicates_in_both_representations() {
    for n in [0, 1, 2, 7, 17, 1024] {
        let mut rows: Vec<_> =
            (0..n).map(|i| Rela { r_offset: i as u64 / 3 * 7, r_info: i as u64 + 1, r_addend: -(i as i64) }).collect();
        for reverse in [false, true] {
            if reverse {
                rows.reverse();
            }
            let compact: Vec<_> = rows.iter().map(|&row| CompactRela::encode(row).unwrap()).collect();
            for relas in [Relocations::Full(&rows), Relocations::Compact(&compact)] {
                let sorted = relas.is_sorted_by_key(|row| row.r_offset);
                let mut first = 0;
                for offset in 0..n as u64 * 7 / 3 + 10 {
                    // Repeated queries must still choose the first duplicate.
                    for _ in 0..2 {
                        let expected = rows.iter().copied().find(|row| row.r_offset == offset);
                        assert_eq!(find(&relas, sorted, &mut first, offset).map(fields), expected.map(fields));
                    }
                }
            }
        }
    }
}

#[test]
fn full_relocations_keep_wide_offsets_and_addends() {
    let rows = [1, u64::from(u32::MAX) + 7, u64::MAX].map(|offset| Rela {
        r_offset: offset,
        r_info: 0x1_0000_0002,
        r_addend: i64::MIN,
    });
    let relas = Relocations::Full(&rows);
    let mut first = 0;
    for offset in [0, 1, 2, u64::from(u32::MAX) + 7, u64::MAX] {
        let expected = rows.iter().copied().find(|row| row.r_offset == offset);
        assert_eq!(find(&relas, true, &mut first, offset).map(fields), expected.map(fields));
    }
}

#[test]
fn pubnames_offsets_must_fit_in_their_own_unit() {
    use bald_elf_types::Arch;
    use bald_input_storage::LinkStorage;

    // An empty ELF64 object. These units have no relocations.
    let mut elf = [0u8; 193];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (at, value) in [
        (16, 1),
        (18, 62),
        (20, 1),
        (40, 64),
        (52, 64),
        (58, 64),
        (60, 2),
        (62, 1),
        (128 + 4, 3),
        (128 + 24, 192),
        (128 + 32, 1),
    ] {
        elf[at] = value;
    }
    let storage = LinkStorage::new();
    let object =
        bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &storage, "empty.o", &elf)).unwrap();
    for (header, width) in [(4, 4), (12, 8)] {
        let mut data = [0u8; 64];
        let length = header - width;
        data[..length].fill(0xff);
        data[length] = (2 + 2 * width) as u8;
        data[header] = 2;
        data[header + 2] = 42;
        let mut units = Vec::new();
        super::read_units::<true>(object, &data, &Relocations::Full(&[]), &[], &[], Arch::X86_64, &mut units).unwrap();
        assert_eq!(units.len(), 1);
        assert_eq!(units[0].unit_offset, 42);
        // The last offset byte exists in the section but belongs to the next unit.
        data[length] = (2 + width - 1) as u8;
        let mut units = Vec::new();
        assert!(
            super::read_units::<true>(object, &data, &Relocations::Full(&[]), &[], &[], Arch::X86_64, &mut units)
                .is_err()
        );
        assert!(units.is_empty());
    }
}
