use super::{HighParts, LowError, set_lo12_i, set_lo12_s};
use std::mem::ManuallyDrop;

// Decode both final instruction formats and check every bit outside the field.
fn check_fields(word: u32, value: i64, low: u32) {
    let i = set_lo12_i(word, value);
    let s = set_lo12_s(word, value);
    assert_eq!(i >> 20, low);
    assert_eq!(((s >> 25) << 5) | ((s >> 7) & 31), low);
    assert_eq!((i ^ word) << 12, 0);
    assert_eq!((s ^ word) & !(127 << 25 | 31 << 7), 0);
}

// The LO12 label names the only AUIPC in this section. An arbitrary
// addend cannot shift the lookup or change the encoded instruction.
#[kani::proof]
#[kani::unwind(2)]
fn lld_low_uses_its_label_without_the_addend() {
    let (label, expected, addend): (u64, i64, i64) = kani::any();
    let highs = ManuallyDrop::new(HighParts::One(label, expected));
    let value = highs.paired_low(label, addend, true, || unreachable!()).ok();
    assert!(value == Some(expected));
    check_fields(kani::any(), value.unwrap(), expected as u32 % 4096);
    kani::cover!(addend == 4 && label == 0, "displaced past the high");
    kani::cover!(addend == -4 && label == 4, "displaced before the high");
    kani::cover!(addend == 1 && expected < 0, "odd displacement, negative target");
}

// The label passed the section-symbol checks. Model one indexed high
// and supply the GOT classification from its relocation. The low part
// is a signed twelve-bit displacement from the already written high.
#[kani::proof]
#[kani::unwind(2)]
fn gnu_low_must_fit_the_already_written_high() {
    let (label, key, value, addend, got): (u64, u64, i64, i64, bool) = kani::any();
    let highs = ManuallyDrop::new(HighParts::One(key, value));
    let result = highs.paired_low(label, addend, false, || got);
    if label != key {
        assert!(matches!(result, Err(LowError::Missing)));
        kani::cover!(label.wrapping_add(addend as u64) == key, "addend cannot create a missing pair");
        return;
    }
    let signed = i128::from(value & 4095) - if value & 2048 == 0 { 0 } else { 4096 };
    let adjusted = signed + i128::from(addend);
    let allowed = addend == 0 || !got && (-2048..2048).contains(&adjusted);
    assert!(result.is_ok() == allowed);
    match result {
        Ok(actual) => {
            assert_eq!(actual, (i128::from(value) + i128::from(addend)) as i64);
            check_fields(kani::any(), actual, adjusted as u32 & 4095);
            kani::cover!(!got && addend != 0 && adjusted == -2048, "lowest encodable displacement");
            kani::cover!(got && addend == 0, "zero addend on a GOT pair");
        }
        Err(LowError::Got) => {
            assert!(got && addend != 0);
            kani::cover!(adjusted == 0, "GOT prohibits even a fitting adjustment");
        }
        Err(LowError::Carry(before, after)) => {
            assert!(!got && before != after);
            kani::cover!(adjusted == 2048, "carry by one");
            kani::cover!(adjusted == -2049, "borrow by one");
        }
        Err(LowError::Missing) => unreachable!(),
    }
}
