use super::{OutputSegmentId, Rebase, encode_sorted_rebases, rebase_run};

#[kani::proof]
#[kani::unwind(5)]
fn run_length_survives_the_immediate_to_uleb_boundary() {
    let count = u64::from(kani::any::<u16>());
    kani::assume(count > 0);
    let mut bytes = Vec::with_capacity(4);
    rebase_run(&mut bytes, count);
    if count < 16 {
        assert_eq!(bytes.len(), 1);
        assert_eq!(bytes[0], 0x50 + count as u8);
    } else {
        assert_eq!(bytes[0], 0x60);
        let mut value = 0;
        for i in 1..bytes.len() {
            let byte = bytes[i];
            assert_eq!(byte >= 128, i + 1 < bytes.len());
            value |= u64::from(byte & 127) << (7 * (i - 1));
        }
        assert_eq!(value, count);
    }
    kani::cover!(count == 16, "first extended run");
}

// Both stream fixtures use one-byte offsets. Assert this at
// every call. The run-length proof above uses the real ULEB encoder.
#[allow(dead_code, reason = "called through kani::stub")]
fn short_offset(out: &mut Vec<u8>, offset: u64) {
    assert!(offset < 128);
    out.push(offset as u8);
}

#[kani::proof]
#[kani::stub(super::uleb, short_offset)]
#[kani::unwind(2)]
fn two_rebases_use_a_run_only_for_adjacent_locations_in_the_same_segment() {
    let offset = u64::from(kani::any::<u8>() & 63);
    let width = if kani::any() { super::PointerWidth::Bits32 } else { super::PointerWidth::Bits64 };
    let other = offset + width as u64 + u64::from(kani::any::<u8>() & 31);
    let segment = usize::from(kani::any::<bool>());
    let entry = |i, seg_off| Rebase { seg: OutputSegmentId::from_usize_unchecked(i), seg_off, auth: None };
    let mut bytes = Vec::with_capacity(8);
    assert!(
        encode_sorted_rebases(
            &mut bytes,
            super::SortedRebases::new(&mut [entry(0, offset), entry(segment, other)]).unwrap(),
            width,
        )
        .is_ok()
    );
    assert_eq!((bytes[0], bytes[1], bytes[2]), (0x11, 0x20, offset as u8));
    if segment == 0 && other - offset == width as u64 {
        assert_eq!(bytes.len(), 5);
        assert_eq!((bytes[3], bytes[4]), (0x52, 0));
    } else {
        assert_eq!(bytes.len(), 8);
        assert_eq!(
            (bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]),
            (0x51, 0x20 + segment as u8, other as u8, 0x51, 0)
        );
    }
    kani::cover!(segment == 1 && other == offset + width as u64, "segment change breaks a contiguous run");
}

#[kani::proof]
#[kani::stub(super::uleb, short_offset)]
#[kani::unwind(2)]
fn replacing_the_override_keeps_the_weak_location() {
    let name: u8 = kani::any();
    kani::assume(name != 0);
    let segment = kani::any::<u8>() & 15;
    let offset = kani::any::<u8>() & 127;
    let bind = super::WeakBind {
        seg: OutputSegmentId::from_usize_unchecked(usize::from(segment)),
        seg_off: u64::from(offset),
        name: vec![b'x'],
        addend: 0,
        auth: None,
    };
    let mut out = Vec::with_capacity(16);
    let definition = [name];
    assert!(super::encode_sorted_weak(&mut out, &[bind], [definition.as_slice()].into_iter()).is_ok());
    let start = if name < b'x' { 4 } else { 1 };
    assert_eq!(out[0], 0x51);
    assert_eq!(out[start], if name == b'x' { 0x48 } else { 0x40 });
    assert_eq!((out[start + 1], out[start + 2]), (b'x', 0));
    assert_eq!((out[start + 3], out[start + 4], out[start + 5]), (0x70 + segment, offset, 0x90));
    let definition = if name <= b'x' { 1 } else { 7 };
    assert_eq!((out[definition], out[definition + 1], out[definition + 2]), (0x48, name, 0));
    assert_eq!(out[if name == b'x' { 7 } else { 10 }], 0);
    kani::cover!(name < b'x', "new override before binding");
    kani::cover!(name > b'x', "new override after binding");
}

#[kani::proof]
fn segment_indices_never_overwrite_opcode_bits() {
    let index: u8 = kani::any();
    let seg = OutputSegmentId::from_usize_unchecked(usize::from(index));
    let rebase = super::with_segment::<{ super::REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB }>(seg);
    let bind = super::with_segment::<{ super::BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB }>(seg);
    if index < 16 {
        assert_eq!(rebase, Ok(0x20 + index));
        assert_eq!(bind, Ok(0x70 + index));
    } else {
        assert_eq!(rebase, Err(index));
        assert_eq!(bind, Err(index));
    }
    kani::cover!(index == 16, "first unrepresentable segment");
}
