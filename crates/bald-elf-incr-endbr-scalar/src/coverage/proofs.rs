use super::field;
use bald_elf_types::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32,
};

#[kani::proof]
fn ownership_range_matches_elf64_record() {
    let offset: u64 = kani::any();
    let kind: u32 = kani::any();
    let mut row: [u8; 24] = kani::any();
    row[..8].copy_from_slice(&offset.to_le_bytes());
    row[8..12].copy_from_slice(&kind.to_le_bytes());
    let width = match kind {
        R_X86_64_NONE => Some(0u128),
        R_X86_64_64 | R_X86_64_PC64 => Some(8),
        R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_32 | R_X86_64_32S => Some(4),
        _ => None,
    };
    let expected = width.and_then(|w| u64::try_from(u128::from(offset) + w).ok()).map(|end| (offset, end));
    assert_eq!(field(&row), expected);
}
