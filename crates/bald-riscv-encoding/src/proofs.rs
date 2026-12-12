use super::{fits_branch, set_branch, set_jal, set_rvc_branch, set_rvc_jump};

// Instruction bit for each immediate bit, starting with displacement
// bit one. The high bit contributes a negative weight. The remaining
// instruction bits must survive even when the old displacement was stale.
fn verify(value: i64, old: u32, encoded: u32, positions: &[u8]) {
    let mut kept = u32::MAX;
    let mut decoded = 0;
    for (i, &bit) in positions.iter().enumerate() {
        kept &= !(1u32 << bit);
        let weight = 2i64 << i;
        if (encoded >> bit) & 1 != 0 {
            decoded += if i + 1 == positions.len() { -weight } else { weight };
        }
    }
    assert!(decoded == value);
    assert!((encoded ^ old) & kept == 0);
}

#[kani::proof]
#[kani::unwind(21)]
fn branch_fields_and_reach_match_the_isa() {
    let (form, value, instruction): (u8, i64, u32) = kani::any();
    let bits = match form {
        0 => 12,
        1 => 20,
        2 => 8,
        _ => 11,
    };
    let limit = 1i64 << bits;
    let valid = value % 2 == 0 && (-limit..limit).contains(&value);
    assert!(fits_branch(value, bits) == valid);
    kani::cover!(value == limit, "first positive overflow");
    kani::cover!(value == -limit - 2, "first negative even overflow");
    kani::cover!(value == limit - 1, "odd displacement inside signed range");
    if !valid {
        return;
    }
    let half = instruction & 0xffff;
    match form {
        0 => verify(value, instruction, set_branch(instruction, value), &[8, 9, 10, 11, 25, 26, 27, 28, 29, 30, 7, 31]),
        1 => verify(
            value,
            instruction,
            set_jal(instruction, value),
            &[21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 20, 12, 13, 14, 15, 16, 17, 18, 19, 31],
        ),
        2 => verify(value, half, set_rvc_branch(half, value), &[3, 4, 10, 11, 2, 5, 6, 12]),
        _ => verify(value, half, set_rvc_jump(half, value), &[3, 4, 5, 11, 2, 7, 6, 9, 10, 8, 12]),
    }
    kani::cover!(form == 0 && value == -4096, "branch lower endpoint");
    kani::cover!(form == 1 && value == 1048574, "jal upper endpoint");
    kani::cover!(form == 2 && value == 254, "compressed branch upper endpoint");
    kani::cover!(form == 3 && value == -2048, "compressed jump lower endpoint");
}
