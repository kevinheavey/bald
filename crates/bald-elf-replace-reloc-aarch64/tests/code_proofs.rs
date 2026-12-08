#![cfg(kani)]

use bald_elf_replace_reloc_aarch64::code::{STUB_SIZE, stub, thunk, thunk_size};

#[kani::proof]
#[kani::unwind(6)]
fn moved_function_branches_to_its_body_from_the_branch_instruction() {
    let (guarded, at, to): (bool, u64, u64) = kani::any();
    let bytes = if guarded { 8 } else { 4 };
    // The instruction sequence fits, including when its last byte is u64::MAX.
    kani::assume(at & 3 == 0 && at <= u64::MAX - (bytes - 1));
    let pc = if guarded { at + 4 } else { at };
    let delta = to.wrapping_sub(pc) as i64;
    let code = thunk(guarded, at, to);
    assert_eq!(code.is_ok(), to & 3 == 0 && (-(1 << 27)..1 << 27).contains(&delta));
    if let Ok(code) = code {
        assert_eq!(thunk_size(guarded), bytes);
        assert_eq!(code.len() as u64, bytes);
        if guarded {
            assert_eq!(code.first_chunk::<4>(), Some(&0xd503_245fu32.to_le_bytes())); // BTI c
        }
        let branch = u32::from_le_bytes(*code.last_chunk::<4>().unwrap());
        assert_eq!(branch >> 26, 0b000101); // B, preserving the link register
        let displacement = i64::from((branch << 6) as i32 >> 4); // SignExtend(imm26:00)
        assert_eq!(pc.wrapping_add_signed(displacement), to);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn import_stub_loads_the_slot_and_passes_its_address_to_the_resolver() {
    let (at, slot): (u64, u64) = kani::any();
    let page = at & !0xfff;
    let page_delta = (slot & !0xfff).wrapping_sub(page) as i64;
    let code = stub(at, slot);
    assert_eq!(code.is_ok(), slot & 7 == 0 && (-(1i64 << 32)..1 << 32).contains(&page_delta));
    if let Ok(code) = code {
        assert_eq!(code.len() as u64, STUB_SIZE);
        let words: [[u8; 4]; 4] = code.as_chunks::<4>().0.try_into().unwrap();
        let [adrp, ldr, add, br] = words.map(u32::from_le_bytes);
        assert_eq!(adrp & 0x9f00_001f, 0x9000_0010); // ADRP x16
        let imm21 = ((adrp >> 5) & 0x7ffff) << 2 | ((adrp >> 29) & 3);
        let pages = i64::from((imm21 << 11) as i32 >> 11);
        let x16 = page.wrapping_add_signed(pages * 4096);
        assert_eq!(ldr & !(0xfff << 10), 0xf940_0211); // LDR x17, [x16, #imm*8]
        assert_eq!(x16.wrapping_add(u64::from((ldr >> 10) & 0xfff) * 8), slot);
        assert_eq!(add & !(0xfff << 10), 0x9100_0210); // ADD x16, x16, #imm
        assert_eq!(x16.wrapping_add(u64::from((add >> 10) & 0xfff)), slot);
        assert_eq!(br, 0xd61f_0220); // BR x17
    }
}
