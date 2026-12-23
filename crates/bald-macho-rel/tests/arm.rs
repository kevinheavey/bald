use bald_macho_arm::{arm_branch_disp, arm_mov_imm, arm_set_branch_disp};
use bald_macho_input::parse_bytes;
use bald_macho_types::{ARM_RELOC_BR24, ARM_RELOC_HALF, ARM_RELOC_PAIR, ARM_THUMB_RELOC_BR22};

fn put(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn get(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

fn object(text: &[u32], target_size: usize, data_size: usize, relocs: &[(u32, u32)], external: bool) -> Vec<u8> {
    let segment_size = 56 + 3 * 68;
    let data_start = 28 + segment_size + 24;
    let text_size = text.len() * 4;
    let reloc_start = data_start + text_size + target_size + data_size;
    let sym_start = reloc_start + relocs.len() * 8;
    let strings = if external { &b"\0_ext\0"[..] } else { &b"\0"[..] };
    let str_start = sym_start + if external { 12 } else { 0 };
    let mut bytes = vec![0; str_start + strings.len()];
    put(&mut bytes, 0, bald_macho_types::MH_MAGIC);
    put(&mut bytes, 4, bald_macho_types::CPU_TYPE_ARM as u32);
    put(&mut bytes, 8, 9);
    put(&mut bytes, 12, bald_macho_types::MH_OBJECT);
    put(&mut bytes, 16, 2);
    put(&mut bytes, 20, (segment_size + 24) as u32);
    put(&mut bytes, 28, bald_macho_types::LC_SEGMENT);
    put(&mut bytes, 32, segment_size as u32);
    put(&mut bytes, 28 + 48, 3);
    for (index, (name, segment, address, size, offset)) in [
        ("__text", "__TEXT", 0, text_size, data_start),
        ("__target", "__TEXT", text_size, target_size, data_start + text_size),
        ("__data", "__DATA", text_size + target_size, data_size, data_start + text_size + target_size),
    ]
    .into_iter()
    .enumerate()
    {
        let section = 28 + 56 + index * 68;
        bytes[section..section + name.len()].copy_from_slice(name.as_bytes());
        bytes[section + 16..section + 16 + segment.len()].copy_from_slice(segment.as_bytes());
        put(&mut bytes, section + 32, address as u32);
        put(&mut bytes, section + 36, size as u32);
        put(&mut bytes, section + 40, offset as u32);
        put(&mut bytes, section + 44, 2);
        if index < 2 {
            put(&mut bytes, section + 56, 0x8000_0400);
        }
    }
    put(&mut bytes, 28 + 56 + 48, reloc_start as u32);
    put(&mut bytes, 28 + 56 + 52, relocs.len() as u32);
    let symtab = 28 + segment_size;
    put(&mut bytes, symtab, bald_macho_types::LC_SYMTAB);
    put(&mut bytes, symtab + 4, 24);
    put(&mut bytes, symtab + 8, sym_start as u32);
    put(&mut bytes, symtab + 12, u32::from(external));
    put(&mut bytes, symtab + 16, str_start as u32);
    put(&mut bytes, symtab + 20, strings.len() as u32);
    for (index, &word) in text.iter().enumerate() {
        put(&mut bytes, data_start + index * 4, word);
    }
    for (index, &(first, second)) in relocs.iter().enumerate() {
        put(&mut bytes, reloc_start + index * 8, first);
        put(&mut bytes, reloc_start + index * 8 + 4, second);
    }
    if external {
        put(&mut bytes, sym_start, 1);
        put(&mut bytes, sym_start + 4, 1); // N_UNDF | N_EXT
    }
    bytes[str_start..].copy_from_slice(strings);
    bytes
}

#[test]
fn merges_real_arm_scattered_pairs_and_branches() {
    let first = object(&[0; 6], 32, 8, &[], false);
    let second = object(
        &[u32::MAX, 0x70ff_f64f, 0xeb00_0002, 0xebff_fffb, 0xf802_f000, 0xe800_f000],
        8,
        4,
        &[
            (0xa200_0000, 24), // SECTDIFF: target + 7 - data
            (0xa100_0000, 32),
            (0xa900_0004, 24), // Thumb MOVW HALF_SECTDIFF
            (0xa100_ffff, 32),
            (8, (u32::from(ARM_RELOC_BR24) << 28) | (2 << 25) | (1 << 24) | 2),
            (12, (u32::from(ARM_RELOC_BR24) << 28) | (2 << 25) | (1 << 24) | (1 << 27)),
            (16, (u32::from(ARM_THUMB_RELOC_BR22) << 28) | (2 << 25) | (1 << 24) | 2),
            (20, (u32::from(ARM_THUMB_RELOC_BR22) << 28) | (2 << 25) | (1 << 24) | 2),
        ],
        true,
    );
    let mut objects =
        [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
    let bytes = bald_test_support_par::par(|par| {
        bald_macho_rel::build_reusing(
            par,
            &mut objects,
            (2, 0x0009_0000, 0x0009_0000),
            (false, 0),
            false,
            false,
            (false, 15),
            None,
            None,
        )
    })
    .unwrap();
    let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
    let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
    let target = merged.sections.iter().find(|s| s.sectname == "__target").unwrap().addr as u32 + 32;
    let subtrahend = merged.sections.iter().find(|s| s.sectname == "__data").unwrap().addr as u32 + 8;
    let contents = merged.section_bytes(text);
    let relocated = u32::MAX.wrapping_add(target.wrapping_sub(24)).wrapping_sub(subtrahend.wrapping_sub(32));
    assert_eq!(get(contents, 24), relocated);
    assert_eq!(text.reloc_value(0) as u32, target);
    assert_eq!(text.reloc_value(1) as u32, subtrahend);
    assert_eq!(text.reloc_value(2) as u32, target);
    assert_eq!(text.reloc_value(3) as u32, subtrahend);
    let mov = arm_mov_imm(get(contents, 28), true) as u32;
    assert_eq!((text.relocs[3].symbolnum() & 0xffff) << 16 | mov, relocated);
    let local_site = text.addr as i64 + 32;
    assert_eq!(local_site + 8 + arm_branch_disp(get(contents, 32), false), i64::from(target));
    let extern_site = text.addr as i64 + 36;
    assert_eq!(extern_site + 8 + arm_branch_disp(get(contents, 36), false), 0);
    assert!(text.relocs[5].is_extern());
    let thumb_site = text.addr as i64 + 40;
    assert_eq!(thumb_site + 4 + arm_branch_disp(get(contents, 40), true), i64::from(target));
    let blx_site = text.addr as i64 + 44;
    assert_eq!(((blx_site + 4) & !3) + arm_branch_disp(get(contents, 44), true), i64::from(target));
    // Check the actual on-disk scattered bit and type, not just normalized entries.
    let reloff = get(&bytes, 28 + 56 + 48) as usize;
    assert_eq!(get(&bytes, reloff) & 0xff00_0000, 0xa200_0000);
    assert_eq!(get(&bytes, reloff + 24) & 0xff00_0000, 0xa100_0000);
}

#[test]
fn merges_local_mov_pair_and_scattered_pointer_addends() {
    let first = object(&[0; 3], 32, 8, &[], false);
    let second = object(
        &[0xe300_000c, 15, 4],
        8,
        4,
        &[
            (0, (u32::from(ARM_RELOC_HALF) << 28) | 2),
            (0, (u32::from(ARM_RELOC_PAIR) << 28) | 0x00ff_ffff),
            (0xa000_0004, 12),
            (0xe000_0008, 12),
        ],
        false,
    );
    let mut objects =
        [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
    let bytes = bald_test_support_par::par(|par| {
        bald_macho_rel::build_reusing(
            par,
            &mut objects,
            (2, 0x0009_0000, 0x0009_0000),
            (false, 0),
            false,
            false,
            (false, 15),
            None,
            None,
        )
    })
    .unwrap();
    let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
    let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
    let target = merged.sections.iter().find(|s| s.sectname == "__target").unwrap().addr as u32 + 32;
    let contents = merged.section_bytes(text);
    let mov = u32::from(arm_mov_imm(get(contents, 12), false));
    assert_eq!((text.reloc_value(1) as u32 & 0xffff) << 16 | mov, target);
    assert_eq!(get(contents, 16), target + 3);
    assert_eq!(get(contents, 20), target - (text.addr as u32 + 20));
    assert_eq!(text.reloc_value(2) as u32, target);
    assert_eq!(text.reloc_value(3) as u32, target);
    let reloff = get(&bytes, 28 + 56 + 48) as usize;
    assert_eq!(get(&bytes, reloff + 12), 0x10ff_ffff);
}

#[test]
fn scattered_difference_with_plain_pair_rebases_implicit_zero() {
    let first = object(&[0], 4, 4, &[], false);
    let second = object(
        &[8],
        4,
        4,
        &[(0xa200_0000, 4), (0, (u32::from(ARM_RELOC_PAIR) << 28) | (2 << 25) | 0x00ff_ffff)],
        false,
    );
    let mut objects =
        [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
    let bytes = bald_test_support_par::par(|par| {
        bald_macho_rel::build_reusing(
            par,
            &mut objects,
            (2, 0x0009_0000, 0x0009_0000),
            (false, 0),
            false,
            false,
            (false, 15),
            None,
            None,
        )
    })
    .unwrap();
    let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
    let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
    let target = merged.sections.iter().find(|s| s.sectname == "__target").unwrap().addr as u32 + 4;
    let subtrahend = text.addr as u32 + 4;
    assert_eq!(get(merged.section_bytes(text), 4), target - subtrahend + 4);
    assert_eq!(text.reloc_value(0) as u32, target);
    assert_eq!(text.reloc_value(1) as u32, subtrahend);
    let reloff = get(&bytes, 28 + 56 + 48) as usize;
    assert_eq!(get(&bytes, reloff + 8), 0xa100_0000);
}

#[test]
fn keeps_external_movt_addend_in_instruction_and_pair() {
    let first = object(&[0], 4, 4, &[], false);
    let second = object(
        &[0xe341_0234],
        4,
        4,
        &[
            (0, (u32::from(ARM_RELOC_HALF) << 28) | (1 << 27) | (1 << 25)),
            (0xbeef, (u32::from(ARM_RELOC_PAIR) << 28) | (1 << 25) | 0x00ff_ffff),
        ],
        true,
    );
    let mut objects =
        [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
    let bytes = bald_test_support_par::par(|par| {
        bald_macho_rel::build_reusing(
            par,
            &mut objects,
            (2, 0x0009_0000, 0x0009_0000),
            (false, 0),
            false,
            false,
            (false, 15),
            None,
            None,
        )
    })
    .unwrap();
    let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
    let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
    assert_eq!(get(merged.section_bytes(text), 4), 0xe341_0234);
    assert!(text.relocs[0].is_extern());
    assert_eq!(text.reloc_value(1) as u32 & 0xffff, 0xbeef);
    let reloff = get(&bytes, 28 + 56 + 48) as usize;
    assert_eq!(get(&bytes, reloff + 8), 0xbeef);
}

#[test]
fn arm_branch_encodings_keep_mode_and_reject_overflow() {
    for (word, thumb, blx, displacement) in [
        (0xeb00_0000, false, false, -28i128),
        (0xfa00_0000, false, true, 14),
        (0xf800_f000, true, false, -26),
        (0xe800_f000, true, true, 28),
    ] {
        let encoded = arm_set_branch_disp(word, thumb, blx, displacement).unwrap();
        assert_eq!(arm_branch_disp(encoded, thumb), displacement as i64);
        assert_eq!(
            encoded & if thumb { 0xd000_f800 } else { 0xfe00_0000 },
            word & if thumb { 0xd000_f800 } else { 0xfe00_0000 }
        );
    }
    assert!(arm_set_branch_disp(0xeb00_0000, false, false, 1 << 25).is_none());
    assert!(arm_set_branch_disp(0xe800_f000, true, true, 2).is_none());
}
