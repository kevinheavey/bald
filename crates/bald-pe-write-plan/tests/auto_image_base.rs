#![cfg(kani)]
//! Check GNU ld's automatic base for every start and up to three ASCII bytes.
//! The companion proof checks the field projection for any final hash.

use bald_pe_write_plan::image_base::auto_image_base;

#[kani::proof]
#[kani::unwind(4)]
fn automatic_bases_fit_their_field_for_any_start() {
    let bytes: [u8; 3] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= bytes.len() && bytes[..len].is_ascii());
    let output = std::str::from_utf8(&bytes[..len]).unwrap();
    let start: Option<u64> = kani::any();
    let i386: bool = kani::any();
    let base = auto_image_base(output, i386, start);
    // These short names never overflow the unmasked hash arithmetic.
    let mut hash = 0u64;
    for &byte in &bytes[..len] {
        let sum = hash + u64::from(byte) * 131_073;
        hash = sum ^ (sum / 4);
    }
    let sum = hash + len as u64 * 131_073;
    let hash = sum ^ (sum / 4);
    let (default, range) = if i386 { (0x6150_0000, 0x0ffc_0000) } else { (0x1_c000_0000, 0x1_ffff_0000) };
    let offset = base.wrapping_sub(start.unwrap_or(default));
    let field = if i386 { u64::from(u32::MAX) } else { u64::MAX };
    assert!(offset & field == (hash * 65_536) & range);
    if i386 {
        assert!(base <= u64::from(u32::MAX));
        assert_eq!(offset & 0xffff_ffff & !range, 0);
    } else {
        assert_eq!(offset & !range, 0);
    }
}
