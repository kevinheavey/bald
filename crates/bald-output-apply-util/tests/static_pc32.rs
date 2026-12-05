#![cfg(kani)]

use bald_output_apply_util::pc32_value;

/// A signed four-byte displacement must reconstruct the requested target
/// from P in the ELF64 address space. The wide sum cannot overflow i128.
#[kani::proof]
fn pc32_represents_target_exactly() {
    let symbol: u64 = kani::any();
    let addend: i64 = kani::any();
    let place: u64 = kani::any();
    let displacement = i128::from(symbol) + i128::from(addend) - i128::from(place);
    let bits = displacement as u64;
    let signed_field = bits as i32;

    let result = pc32_value(symbol as i64, addend, place as i64);
    assert_eq!(result.is_ok(), i64::from(signed_field) as u64 == bits);
    if let Ok(field) = result {
        assert_eq!(field, signed_field as u32);
        let reached = place.wrapping_add_signed(i64::from(field as i32));
        assert_eq!(reached, symbol.wrapping_add_signed(addend));
    }
}
