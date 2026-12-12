#[kani::proof]
#[kani::unwind(14)]
fn x86_thunk_uses_signed_displacement_from_next_instruction() {
    let (at, target): (u64, u64) = kani::any();
    let pc = i128::from(at) + 5;
    let result = super::code(bald_macho_core::Arch::X86_64, at, target);
    let delta = i128::from(target) - pc;
    assert_eq!(result.is_ok(), (-2147483648..2147483648).contains(&delta));
    if let Ok(bytes) = result {
        assert_eq!(bytes.len(), 12);
        assert_eq!(bytes[0], 0xe9);
        let encoded = i32::from_le_bytes(bytes[1..5].try_into().unwrap());
        assert_eq!(pc + i128::from(encoded), i128::from(target));
        assert!(bytes[5..].iter().all(|&b| b == 0xcc));
        kani::cover!(encoded == i32::MIN, "furthest backward jump");
    }
}
