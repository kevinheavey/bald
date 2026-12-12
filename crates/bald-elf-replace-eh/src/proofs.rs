use super::{fde_at, move_records, replacement_cie};

/// A serialized zPLR CIE and FDE. Personality (indirect), initial PC, and
/// LSDA are separate fields. The remaining bytes include range and CFI.
fn fixture(encoding: u8, words: [u32; 3]) -> [u8; 56] {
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
    for (at, raw) in [19, 36, 45].into_iter().zip(words) {
        data[at..at + 4].copy_from_slice(&raw.to_le_bytes());
    }
    data
}

fn fixture_fde(encoding: u8) -> super::Fde {
    super::Fde { start: 28, end: 56, cie: 0, begin: 36, range: 40, encoding, lsda: Some((45, encoding)) }
}

// Prove the exact inputs to move_records for every fixture, independently
// of the source and destination addresses used in the relocation proof.
#[kani::proof]
#[kani::unwind(6)]
fn moving_record_fixture_has_the_expected_layout() {
    let encoding = if kani::any() { 0x1b } else { 0x13 };
    let data = fixture(encoding, kani::any());
    let cie = replacement_cie(&data[..28]).unwrap();
    assert_eq!(cie.personality, Some((19, encoding | 0x80)));
    assert_eq!(fde_at(&data, 28), Some(fixture_fde(encoding)));
}

#[kani::proof]
#[kani::unwind(4)]
fn moving_unwind_records_preserves_their_encoded_targets() {
    let signed: bool = kani::any();
    let encoding = if signed { 0x1b } else { 0x13 };
    let (from, to): (u64, u64) = kani::any();
    // Both loaded sections fit in the address space.
    kani::assume(from <= u64::MAX - 56 && to <= u64::MAX - 56);
    let fields = [19, 36, 45];
    let original: [u32; 3] = kani::any();
    let data = fixture(encoding, original);
    let mut expected = data;
    let mut fits = true;
    let mut absent = false;
    let mut lost_lsda = false;
    for (index, (&at, raw)) in fields.iter().zip(original).enumerate() {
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
    let output = move_records(&data, std::iter::once((19, encoding | 0x80)), &[fixture_fde(encoding)], from, to);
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

/// Two functions share a CIE. Removing the first changes the second FDE's
/// position, its CIE back-reference and the locations of its relocations.
fn check_selection<const MASK: u8>() -> super::Selected {
    use super::{CiePlacement, select_fdes};
    use bald_elf_replace_elf::Rela;

    const CIE: usize = 28;
    const FDE: usize = 24;
    let mut data: [u8; CIE + 2 * FDE] = kani::any();
    data[..19].copy_from_slice(&[24, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'P', b'L', b'R', 0, 1, 0x78, 16, 7, 0x9b]);
    data[23..25].copy_from_slice(&[0x1b, 0x1b]);
    let rela = |offset, sym, kind, addend| Rela { offset, sym, kind, addend };
    let addends: [i64; 5] = kani::any();
    for i in 0..2 {
        let at = CIE + i * FDE;
        data[at..at + 4].copy_from_slice(&20u32.to_le_bytes());
        data[at + 4..at + 8].copy_from_slice(&((at + 4) as u32).to_le_bytes());
        data[at + 16] = 4;
    }
    let relocations = [
        rela(19, 5, 2, addends[0]),
        rela(36, 1, 2, addends[1]),
        rela(45, 3, 2, addends[2]),
        rela(60, 2, 2, addends[3]),
        rela(69, 4, 2, addends[4]),
    ];
    let live = [MASK & 1 != 0, MASK & 2 != 0];
    let fdes = [CIE, CIE + FDE].map(|at| super::Fde {
        start: at,
        end: at + FDE,
        cie: 0,
        begin: at + 8,
        range: at + 12,
        encoding: 0x1b,
        lsda: Some((at + 17, 0x1b)),
    });
    let mut placed = None;
    let place_cie = |cie, next| {
        assert_eq!(cie, 0);
        match placed {
            Some(at) => CiePlacement::Placed(at),
            None => {
                placed = Some(next);
                CiePlacement::CopyThrough(CIE)
            }
        }
    };
    let out = select_fdes(
        &data,
        &fdes,
        &relocations.each_ref(),
        &|r| Some(r.sym as usize),
        &|s| live[s - 1],
        true,
        place_cie,
    )
    .unwrap();
    let count = usize::from(live[0]) + usize::from(live[1]);
    assert_eq!(out.functions.len(), count);
    assert_eq!(out.lsdas.len(), count);
    assert_eq!(out.relocations.len(), usize::from(count != 0) + count * 2);
    if count != 0 {
        assert_eq!(out.relocations[0], relocations[0]);
    }
    assert_eq!(out.bytes.len(), if count == 0 { 0 } else { CIE + FDE * count });
    let byte: usize = kani::any();
    kani::assume(byte < data.len());
    if count > 0 && byte < CIE {
        assert_eq!(out.bytes[byte], data[byte]);
    }
    for (i, keep) in live.into_iter().enumerate() {
        if keep {
            let row = usize::from(i == 1 && live[0]);
            let at = CIE + row * FDE;
            assert_eq!(out.functions[row], 1 + i);
            assert_eq!(out.lsdas[row], 3 + i);
            assert_eq!(out.relocations[2 * row + 1], rela((at + 8) as u64, 1 + i as u32, 2, addends[1 + 2 * i]));
            assert_eq!(out.relocations[2 * row + 2], rela((at + 17) as u64, 3 + i as u32, 2, addends[2 + 2 * i]));
            if (at..at + FDE).contains(&byte) {
                let within = byte - at;
                let expected = if (4..8).contains(&within) {
                    ((at + 4) as u32).to_le_bytes()[within - 4]
                } else {
                    data[CIE + i * FDE + within]
                };
                assert_eq!(out.bytes[byte], expected);
            }
        }
    }
    out
}

// Check the four liveness assignments separately to keep each SAT instance small.
#[kani::proof]
#[kani::unwind(6)]
fn collecting_unwind_records_keeps_neither() {
    let out = check_selection::<0>();
    kani::cover!(out.bytes.is_empty(), "last dead function drops the CIE");
}

#[kani::proof]
#[kani::unwind(6)]
fn collecting_unwind_records_keeps_first() {
    let out = check_selection::<1>();
    kani::cover!(out.functions[0] == 1, "retiring the second function preserves the first");
}

#[kani::proof]
#[kani::unwind(6)]
fn collecting_unwind_records_keeps_second() {
    let out = check_selection::<2>();
    kani::cover!(
        out.functions[0] == 2 && out.relocations[1].offset == 36,
        "second live FDE moves into retired first record"
    );
}

#[kani::proof]
#[kani::unwind(6)]
fn collecting_unwind_records_keeps_both() {
    let out = check_selection::<3>();
    kani::cover!(out.functions.len() == 2 && out.relocations.len() == 5, "both live functions share one emitted CIE");
}

/// A large input can consist entirely of individually representable FDEs.
/// Its output can still exceed the back-reference limit after first-use placement.
#[cfg(target_pointer_width = "64")]
#[kani::proof]
fn compacted_cie_pointer_reaches_its_owner_or_declines() {
    use super::cie_pointer;

    let (fde, cie): (usize, usize) = kani::any();
    let field = fde as u128 + 4;
    let encoded = cie_pointer(fde, cie);
    assert_eq!(encoded.is_some(), cie <= fde && field - cie as u128 <= u128::from(u32::MAX));
    if let Some(pointer) = encoded {
        assert_eq!(field - u128::from(pointer), cie as u128);
    }
    kani::cover!(encoded == Some(u32::MAX), "maximum CIE back-reference remains representable");

    // Input order A, B, FDE(B), FDE(A), FDE(B). A and FDE(A) can
    // contain long CFI programs. The output places B and FDE(B) first.
    let large: usize = kani::any();
    kani::assume((1 << 30..=1usize << 31).contains(&large));
    let small_cie = 28;
    let small_fde = 24;
    let first_b = large + small_cie;
    let first_a = first_b + small_fde;
    let last_b = first_a + large;
    assert!(cie_pointer(first_b, large).is_some());
    assert!(cie_pointer(first_a, 0).is_some());
    assert!(cie_pointer(last_b, large).is_some());
    let compacted = cie_pointer(last_b, 0);
    kani::cover!(compacted.is_none(), "first-use placement puts a previously reachable CIE out of range");
}
