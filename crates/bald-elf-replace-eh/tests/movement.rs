use bald_elf_replace_eh::{moved, parse};

/// A zLR CIE followed by an FDE with a four-byte LSDA and trailing CFI bytes.
fn frame(encoding: u8, pc: u32, lsda: u32) -> [u8; 48] {
    let mut data = [0; 48];
    data[..20]
        .copy_from_slice(&[16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'L', b'R', 0, 1, 0x78, 16, 2, encoding, encoding, 0]);
    data[20] = 24;
    data[24] = 24;
    data[28..32].copy_from_slice(&pc.to_le_bytes());
    data[32] = 16;
    data[36] = 4;
    data[37..41].copy_from_slice(&lsda.to_le_bytes());
    data
}

#[test]
fn absent_lsda_survives_movement() {
    let data = frame(0x1b, 512, 0);
    let out = moved(&data, &parse(&data).unwrap(), 0x1000, 0x1100).unwrap();
    let mut expected = data;
    expected[28..32].copy_from_slice(&256u32.to_le_bytes());
    assert_eq!(out, expected);
}

#[test]
fn an_unrepresentable_pointer_declines_the_move() {
    for (encoding, pc, lsda, from, to) in [
        (0x1b, i32::MIN as u32, 0, 0x1000, 0x1001),
        (0x1b, 1, i32::MAX as u32, 0x1001, 0x1000),
        (0x13, 1, 0, 0x1000, 0x1002),
        (0x13, u32::MAX, 0, 0x1001, 0x1000),
        (0x1b, 64, 32, 0x1000, 0x1020),
    ] {
        let data = frame(encoding, pc, lsda);
        assert!(moved(&data, &parse(&data).unwrap(), from, to).is_none());
    }
}

#[test]
fn a_full_width_code_pointer_survives_a_move_beyond_four_gib() {
    let mut data = frame(0x1c, 0, 0).to_vec();
    data.resize(56, 0);
    data[20] = 32;
    data[28..36].copy_from_slice(&(-512i64).to_le_bytes());
    data[36..44].copy_from_slice(&32u64.to_le_bytes());
    data[44] = 8;
    data[45..53].copy_from_slice(&(1u64 << 35).to_le_bytes());
    let frames = parse(&data).unwrap();
    let delta = 1i64 << 33;
    let out = moved(&data, &frames, 0x1000, 0x1000 + delta as u64).unwrap();
    let mut expected = data;
    expected[28..36].copy_from_slice(&(-512 - delta).to_le_bytes());
    expected[45..53].copy_from_slice(&((1i64 << 35) - delta).to_le_bytes());
    assert_eq!(out, expected);
}

#[test]
fn absolute_fields_are_independent_of_the_frame_address() {
    let data = frame(0x03, 512, 1024);
    let out = moved(&data, &parse(&data).unwrap(), 0x1000, 1 << 35).unwrap();
    assert_eq!(out, data);
}
