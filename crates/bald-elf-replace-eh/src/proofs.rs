use super::{fde_at, move_records, parse_cie};

/// A serialized zPLR CIE and FDE. Personality (indirect), initial PC, and
/// LSDA are separate fields. The remaining bytes include range and CFI.
#[kani::proof]
#[kani::unwind(12)]
fn moving_unwind_records_preserves_their_encoded_targets() {
    let signed: bool = kani::any();
    let encoding = if signed { 0x1b } else { 0x13 };
    let (from, to): (u64, u64) = kani::any();
    // Both loaded sections fit in the address space.
    kani::assume(from <= u64::MAX - 56 && to <= u64::MAX - 56);
    let mut data = [0u8; 56];
    data[..18].copy_from_slice(&[24, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'P', b'L', b'R', 0, 1, 0x78, 16, 7]);
    data[18] = encoding | 0x80;
    data[23] = encoding;
    data[24] = encoding;
    data[28] = 24;
    data[32] = 32;
    data[40..44].copy_from_slice(&kani::any::<[u8; 4]>());
    data[44] = 4;
    data[49..56].copy_from_slice(&kani::any::<[u8; 7]>());
    let fields = [19, 36, 45];
    let original: [u32; 3] = kani::any();
    let mut expected = data;
    let mut fits = true;
    let mut absent = false;
    let mut lost_lsda = false;
    for (index, (&at, raw)) in fields.iter().zip(original).enumerate() {
        data[at..at + 4].copy_from_slice(&raw.to_le_bytes());
        let displacement = if signed { i64::from(raw as i32) } else { i64::from(raw) };
        let target = (from + at as u64).wrapping_add_signed(displacement);
        // The loader sign- or zero-extends the serialized word, then adds
        // its address modulo 2^64. Check the target it would actually see.
        let mut word = target.wrapping_sub(to + at as u64) as u32;
        if index == 2 && raw == 0 {
            absent = true;
            word = 0;
        } else {
            let decoded = if signed { i64::from(word as i32) } else { i64::from(word) };
            let reaches = (to + at as u64).wrapping_add_signed(decoded) == target;
            fits &= reaches && (raw == 0) == (word == 0);
            lost_lsda |= index == 2 && raw != 0 && word == 0 && reaches;
        }
        expected[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    let cie = parse_cie(&data, 8, 28).unwrap();
    let fde = fde_at(&data, 28).unwrap();
    let output = move_records(&data, cie.personality.into_iter(), &[fde], from, to);
    assert_eq!(output.is_some(), fits);
    if let Some(output) = output {
        assert_eq!(output.len(), data.len());
        let byte: usize = kani::any();
        kani::assume(byte < data.len());
        assert_eq!(output[byte], expected[byte]);
    }
    kani::cover!(fits && signed && from < to && absent, "signed move preserves absent LSDA");
    kani::cover!(fits && !signed && from > to && !absent, "unsigned move retains three live pointers");
    kani::cover!(lost_lsda && !fits, "LSDA would become the null sentinel");
}
