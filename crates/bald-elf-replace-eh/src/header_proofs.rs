use super::{Fde, Frames, append_header_entries, empty, encode_header};

/// Read the header like a consumer: each signed word is relative to the
/// address of the frame-pointer field or to the start of the search table.
fn target(bytes: &[u8], at: usize, base: u64) -> u64 {
    let delta = i32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    base.wrapping_add_signed(i64::from(delta))
}

fn check_header<const COUNT: usize>(live: u8) -> Option<[(u64, u64); 2]> {
    const FRAME: u64 = 1 << 33;
    let header_at = FRAME.wrapping_add_signed(i64::from(kani::any::<i32>()));
    let delta: [i32; 2] = kani::any();
    let mut data = [0u8; 60];
    data[..20].copy_from_slice(&[16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', 0, 1, 0x78, 16, 1, 0x1b, 0, 0, 0]);
    let fdes = [20, 40].map(|at| Fde {
        start: at,
        end: at + 20,
        cie: 0,
        begin: at + 8,
        range: at + 12,
        encoding: 0x1b,
        lsda: None,
    });
    let mut expected = [(0u64, 0u64); 2];
    let mut count = 0;
    for (i, fde) in fdes.iter().enumerate() {
        data[fde.start] = 16;
        data[fde.start + 4] = (fde.start + 4) as u8;
        data[fde.begin..fde.begin + 4].copy_from_slice(&delta[i].to_le_bytes());
        data[fde.range..fde.range + 4].copy_from_slice(&16u32.to_le_bytes());
        if live & (1 << i) == 0 {
            empty(&mut data, fde).unwrap();
        } else {
            let pc = (i128::from(FRAME) + fde.begin as i128 + i128::from(delta[i])) as u64;
            expected[count] = (pc, FRAME + fde.start as u64);
            count += 1;
        }
    }
    let frames = Frames { data: &data, cies: Default::default(), fdes: fdes.to_vec(), end: data.len() };
    let mut rows = Vec::with_capacity(2);
    append_header_entries(&frames, FRAME, &mut rows).unwrap();
    assert_eq!(count, COUNT);
    assert_eq!(rows.len(), COUNT);
    // The size of the serialized table is fixed for each harness.
    let count = COUNT;
    let mut sorted = [(0, 0); 2];
    for i in 0..count {
        assert_eq!(rows[i], expected[i]);
        sorted[i] = rows[i];
    }
    // A two-row compare-exchange models the parallel lexicographic sort.
    if count == 2 && sorted[1] < sorted[0] {
        sorted.swap(0, 1);
    }
    let result = encode_header(&sorted[..count], FRAME, header_at);
    // Input FDE offsets increase, so equal PCs keep input order.
    if count == 2 && expected[1].0 < expected[0].0 {
        expected.swap(0, 1);
    }
    let fits = |value: u64, base: u64| {
        let diff = i128::from(value) - i128::from(base);
        (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(&diff)
    };
    let possible = fits(FRAME, header_at + 4)
        && expected[..count].iter().all(|&(pc, fde)| fits(pc, header_at) && fits(fde, header_at));
    assert_eq!(result.is_some(), possible);
    if let Some(bytes) = result {
        assert_eq!(bytes.len(), 12 + 8 * count);
        assert_eq!(u32::from_le_bytes(bytes[..4].try_into().unwrap()), u32::from_le_bytes([1, 0x1b, 3, 0x3b]));
        assert_eq!(target(&bytes, 4, header_at + 4), FRAME);
        assert_eq!(u32::from_le_bytes(bytes[8..12].try_into().unwrap()), count as u32);
        for (i, &(pc, fde)) in expected[..count].iter().enumerate() {
            assert_eq!(target(&bytes, 12 + 8 * i, header_at), pc);
            assert_eq!(target(&bytes, 16 + 8 * i, header_at), fde);
        }
        Some(expected)
    } else {
        None
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn rebuilt_header_keeps_both() {
    if let Some(rows) = check_header::<2>(3) {
        kani::cover!(rows[0].1 > rows[1].1, "rebuilt header reverses record order by function address");
        kani::cover!(rows[0].0 == rows[1].0, "equal function addresses retain both FDEs");
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn rebuilt_header_keeps_one() {
    let first: bool = kani::any();
    let rows = check_header::<1>(if first { 1 } else { 2 });
    kani::cover!(first && rows.is_some(), "rebuilt header retains only the first record");
    kani::cover!(!first && rows.is_some(), "rebuilt header retains only the second record");
}

#[kani::proof]
#[kani::unwind(3)]
fn rebuilt_header_keeps_neither() {
    let rows = check_header::<0>(0);
    kani::cover!(rows.is_some(), "empty rebuilt header still points to the frame section");
}

/// Both 16-bit encodings specify a displacement and a range in the same
/// width. Signedness affects the target, and either range can be cleared.
#[kani::proof]
#[kani::unwind(5)]
fn narrow_record_keeps_its_pc_or_declines_movement() {
    use super::{initial_location, move_records, range_of};
    const FRAME: u64 = 1 << 33;
    let signed: bool = kani::any();
    let raw: u16 = kani::any();
    let extent: u16 = kani::any();
    let change: i32 = kani::any();
    let to = FRAME.wrapping_add_signed(i64::from(change));
    let fde = Fde {
        start: 20,
        end: 36,
        cie: 0,
        begin: 28,
        range: 30,
        encoding: if signed { 0x1a } else { 0x12 },
        lsda: None,
    };
    let mut bytes: [u8; 36] = kani::any();
    bytes[28..30].copy_from_slice(&raw.to_le_bytes());
    bytes[30..32].copy_from_slice(&extent.to_le_bytes());
    let value = if signed { i64::from(raw as i16) } else { i64::from(raw) };
    let pc = FRAME.wrapping_add_signed(28 + value);
    assert_eq!(initial_location(&bytes, &fde, FRAME), Some(pc));
    assert_eq!(range_of(&bytes, &fde).unwrap() != 0, extent != 0);
    let adjusted = value - i64::from(change);
    let representable = if signed { i16::try_from(adjusted).is_ok() } else { u16::try_from(adjusted).is_ok() };
    let possible = representable && (value == 0) == (adjusted == 0);
    let result = move_records(&bytes, std::iter::empty(), &[fde], FRAME, to);
    assert_eq!(result.is_some(), possible);
    if let Some(mut moved) = result {
        assert_eq!(initial_location(&moved, &fde, to), Some(pc));
        empty(&mut moved, &fde).unwrap();
        let i: usize = kani::any();
        kani::assume(i < bytes.len());
        let expected = match i {
            28 | 29 => (adjusted as u16).to_le_bytes()[i - 28],
            30 | 31 => 0,
            _ => bytes[i],
        };
        assert_eq!(moved[i], expected);
    }
    kani::cover!(possible && signed && adjusted == i64::from(i16::MIN), "moved PC uses the minimum signed halfword");
    kani::cover!(!possible && !signed && adjusted == 65536, "unsigned halfword movement exceeds its field by one");
}

#[kani::proof]
#[kani::unwind(5)]
fn header_displacements_reach_all_three_elf64_targets_or_decline() {
    let (frame, index, pc, fde): (u64, u64, u64, u64) = kani::any();
    let output = encode_header(&[(pc, fde)], frame, index);
    // Test the value reconstructed from the actual on-disk field width.
    let fits = |value: u64, base: u64| {
        let low = value.wrapping_sub(base) as u32;
        base.wrapping_add_signed(i64::from(low as i32)) == value
    };
    let possible = index.checked_add(4).is_some_and(|field| fits(frame, field)) && fits(pc, index) && fits(fde, index);
    assert_eq!(output.is_some(), possible);
    if let Some(bytes) = output {
        assert_eq!(bytes.len(), 20);
        assert_eq!(target(&bytes, 4, index + 4), frame);
        assert_eq!(target(&bytes, 12, index), pc);
        assert_eq!(target(&bytes, 16, index), fde);
        kani::cover!(
            pc < index && pc.wrapping_sub(index) as i32 == i32::MIN,
            "table encodes the minimum signed displacement"
        );
    }
    kani::cover!(index > u64::MAX - 4 && !possible, "frame pointer field crosses the ELF64 address limit");
}
