use super::{CodeLevel, LEVELS, checked_code_slot, checked_incremental_slot};

#[kani::proof]
fn smallest_fitting_rung() {
    let size: u64 = kani::any();
    let need = u128::from(size) + u128::from(size / 2) + 48;
    match checked_incremental_slot(size) {
        None => {
            assert!(need > (3u128 << 62));
        }
        Some(0) => assert_eq!(size, 0),
        Some(slot) => {
            assert_ne!(size, 0);
            assert!(slot >= 64 && u128::from(slot) >= need);
            let power = slot.is_power_of_two();
            assert!(power || slot % 3 == 0 && (slot / 3).is_power_of_two());
            let previous = if power { slot - slot / 4 } else { slot / 3 * 2 };
            assert!(u128::from(previous) < need);
        }
    }
}

#[kani::proof]
fn smaller_levels_match_wide_alignment() {
    let size: u64 = kani::any();
    let i: usize = kani::any();
    kani::assume((1..=3).contains(&i));
    let (divisor, padding) = match LEVELS[i] {
        CodeLevel::Quarter => (4, 12),
        CodeLevel::Eighth => (8, 3),
        CodeLevel::Sixteenth => (16, 0),
        CodeLevel::Ladder => unreachable!(),
    };
    let n = u128::from(size);
    let expected = if n == 0 { 0 } else { (n + n / divisor + padding).next_multiple_of(16) };
    assert_eq!(checked_code_slot(size, LEVELS[i]), u64::try_from(expected).ok());
}
