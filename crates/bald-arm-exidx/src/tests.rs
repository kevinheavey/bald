use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_arm::EXIDX_CANTUNWIND;

fn exidx_section(addr: u64, size: u64) -> super::OutputSection {
    let mut outputs = bald_layout_script_types::OutSecs::default();
    let id = outputs.get_script_sec(b".ARM.exidx", bald_elf_types::SHF_ALLOC, bald_elf_arm::SHT_ARM_EXIDX, 0);
    let mut section = outputs.secs.swap_remove(id.index());
    section.addr = addr;
    section.size = size;
    section
}

#[test]
fn rewriting_unwind_inputs_preserves_adjacent_output_contents() {
    let section = exidx_section(0x2000, 40);
    let mut image = vec![0xa5; 40];
    super::write_table(
        &mut image,
        &section,
        &[(8, 16)],
        vec![(0x1000, 0x80b0_b0b0, None, true), (0x1020, EXIDX_CANTUNWIND, None, false)],
        (false, true),
        None,
        None,
    )
    .unwrap();
    assert_eq!(&image[..8], &[0xa5; 8]);
    assert_eq!(&image[24..], &[0xa5; 16]);
    let first = Le::get_at::<u32>(&image, 8);
    assert_eq!(super::prel31(first, 0x2008), 0x1000);
    // The table at 0x1000 describes code at 0xf0000000.
    assert_eq!(super::prel31(0x6fff_f000, 0x1000), 0xf000_0000);
}

#[test]
fn prel31_range_checks_signed_bounds_and_32_bit_wrap() {
    use bald_arm_exidx_elide::reach::in_prel31;
    for (target, place, fits) in [
        (0x3fff_ffff, 0, true),
        (0x4000_0000, 0, false),
        (0, 0x4000_0000, true),
        (0, 0x4000_0001, false),
        (0xffff_fff0, 0x10, true),
        (0xffff_0000, 0x8000_0000, false),
    ] {
        assert_eq!(in_prel31(target, place), fits);
    }
}

#[test]
fn unused_leading_slots_repeat_real_coverage_without_changing_lookup() {
    for merge in [false, true] {
        let section = exidx_section(0x4000, 40);
        let mut image = vec![0; 40];
        super::write_table(
            &mut image,
            &section,
            &[],
            vec![
                (0x1000, EXIDX_CANTUNWIND, None, false),
                (0x1010, EXIDX_CANTUNWIND, None, false),
                (0x1100, 0x80a8b0b0, None, true),
                (0x1200, EXIDX_CANTUNWIND, None, false),
                (0x1300, EXIDX_CANTUNWIND, None, false),
            ],
            (false, merge),
            None,
            None,
        )
        .unwrap();
        let rows: Vec<_> = image
            .as_chunks::<8>()
            .0
            .iter()
            .enumerate()
            .map(|(i, row)| {
                (
                    super::prel31(Le::get_at::<u32>(row, 0), 0x4000 + i as u64 * 8),
                    u32::from_le_bytes(row[4..].try_into().unwrap()),
                )
            })
            .collect();
        assert_eq!(rows, [(0x1100, 0x80a8b0b0), (0x1100, 0x80a8b0b0), (0x1100, 0x80a8b0b0), (0x1200, 1), (0x1300, 1)]);
        for pc in [0x1000, 0x1010, 0x10ff, 0x1100, 0x11ff, 0x1200, 0x12ff, 0x1300] {
            let index = rows.partition_point(|e| e.0 <= pc);
            let description = index.checked_sub(1).map_or(EXIDX_CANTUNWIND, |i| rows[i].1);
            assert_eq!(description, if (0x1100..0x1200).contains(&pc) { 0x80a8b0b0 } else { 1 });
        }
    }
}

#[test]
fn used_leading_thunk_and_real_cantunwind_remain_required() {
    let section = exidx_section(0x4000, 32);
    let mut image = vec![0; 32];
    super::write_table(
        &mut image,
        &section,
        &[],
        vec![
            (0x1000, EXIDX_CANTUNWIND, None, true),
            (0x1100, 0x80a8b0b0, None, true),
            (0x1200, EXIDX_CANTUNWIND, None, true),
            (0x1300, EXIDX_CANTUNWIND, None, false),
        ],
        (false, true),
        None,
        None,
    )
    .unwrap();
    for (i, address) in [0x1000, 0x1100, 0x1200, 0x1300].into_iter().enumerate() {
        assert_eq!(super::prel31(Le::get_at::<u32>(&image, i * 8), 0x4000 + i as u64 * 8), address);
    }
}

#[test]
fn spare_slots_use_later_boundaries_before_repeating_leading_coverage() {
    for (merge, slots) in [(true, 4), (false, 5)] {
        let section = exidx_section(0x4000, slots * 8);
        let mut image = vec![0; section.size as usize];
        let entries = std::iter::once((0x1000, EXIDX_CANTUNWIND, None, false))
            .chain((0..4).map(|i| (0x1100 + i * 0x10, 0x80a8b0b0, None, true)))
            .chain(std::iter::once((0x1140, EXIDX_CANTUNWIND, None, false)))
            .collect();
        super::write_table(&mut image, &section, &[], entries, (false, merge), None, None).unwrap();
        let rows: Vec<_> = image
            .as_chunks::<8>()
            .0
            .iter()
            .enumerate()
            .map(|(i, row)| {
                (
                    super::prel31(Le::get_at::<u32>(row, 0), 0x4000 + i as u64 * 8),
                    u32::from_le_bytes(row[4..].try_into().unwrap()),
                )
            })
            .collect();
        assert!(rows.windows(2).all(|pair| pair[0].0 < pair[1].0), "{rows:?}");
        assert_eq!(rows.first(), Some(&(0x1100, 0x80a8b0b0)));
        assert_eq!(rows.last(), Some(&(0x1140, EXIDX_CANTUNWIND)));
        for pc in 0x1100..0x1140 {
            let index = rows.partition_point(|entry| entry.0 <= pc);
            assert_eq!(rows[index - 1].1, 0x80a8b0b0);
        }
    }
}

#[test]
fn lld_keeps_the_reserved_sentinel_after_merged_cantunwind() {
    // One function with .save {r4, lr}, then two separate CANTUNWIND
    // sections. Layout reserves the first two descriptors and a sentinel.
    let section = exidx_section(0x4000, 24);
    let mut image = vec![0; 24];
    super::write_table(
        &mut image,
        &section,
        &[],
        vec![
            (0x1000, 0x80a8_b0b0, None, true),
            (0x100c, EXIDX_CANTUNWIND, None, true),
            (0x1010, EXIDX_CANTUNWIND, None, true),
            (0x1014, EXIDX_CANTUNWIND, None, false),
        ],
        (false, true),
        Some(0x1014),
        None,
    )
    .unwrap();
    for (i, (address, word)) in [(0x1000, 0x80a8_b0b0), (0x100c, 1), (0x1014, 1)].into_iter().enumerate() {
        assert_eq!(super::prel31(Le::get_at::<u32>(&image, i * 8), 0x4000 + i as u64 * 8), address);
        assert_eq!(Le::get_at::<u32>(&image, i * 8 + 4), word);
    }
}
