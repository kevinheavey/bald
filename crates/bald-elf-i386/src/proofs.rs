use super::{Got32Use, R_386_32, R_386_GOT32X, R_386_GOTOFF, R_386_PC32, got32_has_base, got32_use};

// Decode the instruction format and expected retained relocation together.
// The scan rejects base-free PIC operands before consulting the classifier.
// Include all byte strings up to eight bytes, arbitrary offsets, unknown
// relocation kinds, and the complete numeric ranges of addends and flags.
#[kani::proof]
fn got32_scan_and_retained_fields_agree() {
    let bytes: [u8; 8] = kani::any();
    let (len, at, kind, addend): (usize, u64, u32, i64) = kani::any();
    kani::assume(len <= bytes.len());
    let input = &bytes[..len];
    let (pic, moves, suffix): (bool, bool, bool) = kani::any();
    let form = got32_use(input, at, (pic, moves), kind, addend);
    let unchanged = (kind, at, addend);
    let empty = (Got32Use::Slot, unchanged);
    if at < 2 || u128::from(at) + 4 > len as u128 {
        assert!(form == Got32Use::Slot);
        assert_eq!(form.retained(unchanged, suffix), unchanged);
        kani::cover!(at == u64::MAX, "offset too large even before the field");
        kani::cover!(at == 2 && len == 5 && kind == R_386_GOT32X, "truncated field");
        return;
    }
    let op = bytes[at as usize - 2];
    let operand = bytes[at as usize - 1];
    let (mode, reg, rm) = (operand >> 6, operand / 8 % 8, operand % 8);
    let absolute = mode == 0 && rm == 5;
    let based = mode == 2 && rm != 4;
    assert_eq!(got32_has_base(input, at), !absolute);
    let (expected, field) = if kind != R_386_GOT32X || addend != 0 || !(based || absolute) {
        empty
    } else if op == 0xff {
        match (reg, !pic || moves) {
            (2, true) => (Got32Use::Call, (R_386_PC32, if suffix { at - 1 } else { at }, -4)),
            (4, true) => (Got32Use::Jump, (R_386_PC32, at - 1, -4)),
            _ => empty,
        }
    } else if pic && moves {
        if based && op == 0x8b { (Got32Use::Lea, (R_386_GOTOFF, at, 0)) } else { empty }
    } else if op == 0x8b || op == 0x85 || op < 0x40 && op % 8 == 3 {
        (Got32Use::Immediate, (R_386_32, at, 0))
    } else {
        empty
    };
    assert!(form == expected);
    assert_eq!(form.retained(unchanged, suffix), field);
    kani::cover!(form == Got32Use::Call && pic && moves && based, "moving PIC call");
    kani::cover!(form == Got32Use::Jump && absolute && !pic, "absolute executable jump");
    kani::cover!(form == Got32Use::Lea && pic && moves, "GOT-relative load");
    kani::cover!(form == Got32Use::Immediate && pic && !moves, "fixed immediate in PIC output");
    kani::cover!(
        op == 0xff && based && reg == 4 && pic && !moves && addend == 0 && kind == R_386_GOT32X,
        "fixed PIC jump needs a slot"
    );
}
