#![cfg(kani)]

use bald_elf_replace_reloc_riscv64::code::{STUB_SIZE, THUNK_SIZE, entry_slot, stub, thunk};

// AUIPC contributes a signed 20-bit page count. The following instruction
// contributes a signed 12-bit byte offset, including -2048 at the low end.
fn pair_reaches(delta: i64) -> bool {
    const MIN: i64 = -(1 << 19) * 4096 - 2048;
    const MAX: i64 = ((1 << 19) - 1) * 4096 + 2047;
    (MIN..=MAX).contains(&delta)
}

fn pair_address(pc: u64, auipc: u32, second: u32) -> u64 {
    let high = i64::from((auipc & 0xffff_f000) as i32);
    let low = i64::from(second as i32 >> 20);
    pc.wrapping_add_signed(high + low)
}

#[kani::proof]
#[kani::unwind(6)]
fn moved_function_jumps_to_its_body_without_setting_a_return_address() {
    let (at, to): (u64, u64) = kani::any();
    kani::assume(at & 1 == 0); // Instruction addresses are at least halfword aligned.
    let delta = to.wrapping_sub(at) as i64;
    let code = thunk(at, to);
    assert_eq!(code.is_ok(), to & 1 == 0 && pair_reaches(delta));
    if let Ok(code) = code {
        assert_eq!(code.len() as u64, THUNK_SIZE);
        let words: [[u8; 4]; 2] = code.as_chunks::<4>().0.try_into().unwrap();
        let [first, second] = words.map(u32::from_le_bytes);
        let target = if (-(1 << 20)..1 << 20).contains(&delta) {
            assert_eq!(first & 0xfff, 0x06f); // JAL x0
            assert_eq!(second, 0);
            let imm =
                (first >> 31) << 20 | (first & 0xff000) | ((first >> 20) & 1) << 11 | ((first >> 21) & 0x3ff) << 1;
            at.wrapping_add_signed(i64::from((imm << 11) as i32 >> 11))
        } else {
            assert_eq!(first & 0xfff, 0xe17); // AUIPC t3
            assert_eq!(second & 0x000f_ffff, 0xe0067); // JALR x0, imm(t3)
            pair_address(at, first, second) & !1
        };
        assert_eq!(target, to);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn import_stub_loads_the_requested_slot_and_is_read_back_at_the_same_address() {
    let (at, slot): (u64, u64) = kani::any();
    let code = stub(at, slot);
    assert_eq!(code.is_ok(), pair_reaches(slot.wrapping_sub(at) as i64));
    if let Ok(code) = code {
        assert_eq!(code.len() as u64, STUB_SIZE);
        let words: [[u8; 4]; 4] = code.as_chunks::<4>().0.try_into().unwrap();
        let [auipc, ld, jalr, nop] = words.map(u32::from_le_bytes);
        assert_eq!(auipc & 0xfff, 0xe17); // AUIPC t3
        assert_eq!(ld & 0x000f_ffff, 0xe3e03); // LD t3, imm(t3)
        assert_eq!(pair_address(at, auipc, ld), slot);
        assert_eq!(jalr, 0x000e_0367); // JALR t1, 0(t3)
        assert_eq!(nop, 0x0000_0013);
        assert_eq!(entry_slot(code.as_slice().try_into().unwrap(), at), Some(slot));
    }
}

#[kani::proof]
fn existing_plt_entries_name_the_slot_loaded_through_t3() {
    let entry: [u8; 16] = kani::any();
    let at: u64 = kani::any();
    let words: [[u8; 4]; 4] = entry.as_chunks::<4>().0.try_into().unwrap();
    let [upper, load, jump, _] = words.map(u32::from_le_bytes);
    // AUIPC t3; LD t3, imm(t3); JALR t1, 0(t3). The fourth word is never executed.
    let opcode = |word: u32| word & 0x7f;
    let rd = |word: u32| (word >> 7) & 31;
    let funct3 = |word: u32| (word >> 12) & 7;
    let rs1 = |word: u32| (word >> 15) & 31;
    let recognized = opcode(upper) == 0x17
        && rd(upper) == 28
        && opcode(load) == 0x03
        && rd(load) == 28
        && funct3(load) == 3
        && rs1(load) == 28
        && opcode(jump) == 0x67
        && rd(jump) == 6
        && funct3(jump) == 0
        && rs1(jump) == 28
        && jump >> 20 == 0;
    assert_eq!(entry_slot(&entry, at), recognized.then(|| pair_address(at, upper, load)));
}
