#![cfg(kani)]

use bald_elf_replace_arch::Machine;

// A disp32 reaches exactly those addresses reconstructed by sign-extending
// the low four bytes of the difference and adding them to the next RIP.
fn reachable(next: u64, target: u64) -> bool {
    let low = target.wrapping_sub(next) as i32;
    next.wrapping_add_signed(i64::from(low)) == target
}

#[kani::proof]
#[kani::unwind(10)]
fn import_stub_loads_the_requested_slot_relative_to_the_end_of_the_jump() {
    let (at, slot): (u64, u64) = kani::any();
    let next = at.wrapping_add(6);
    let code = Machine::X86_64.stub(at, slot);
    assert_eq!(code.is_ok(), reachable(next, slot));
    if let Ok(code) = code {
        assert_eq!(code.len() as u64, Machine::X86_64.stub_size());
        let [0xff, 0x25, a, b, c, d, 0xcc, 0xcc] = code[..] else { panic!("expected JMP [RIP+disp32] and padding") };
        let disp = i32::from_le_bytes([a, b, c, d]);
        assert_eq!(next.wrapping_add_signed(i64::from(disp)), slot);
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn moved_function_jumps_to_its_body_with_the_requested_landing_pad() {
    let (guarded, at, to): (bool, u64, u64) = kani::any();
    let size = if guarded { 9 } else { 5 };
    let next = at.wrapping_add(size);
    let code = Machine::X86_64.thunk(guarded, at, to);
    assert_eq!(code.is_ok(), reachable(next, to));
    if let Ok(code) = code {
        assert_eq!(code.len() as u64, size);
        assert_eq!(Machine::X86_64.thunk_size(guarded), size);
        let jump = if guarded {
            code.strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa]).expect("expected ENDBR64")
        } else {
            code.as_slice()
        };
        let [0xe9, a, b, c, d] = *jump else { panic!("expected JMP rel32") };
        let disp = i32::from_le_bytes([a, b, c, d]);
        assert_eq!(next.wrapping_add_signed(i64::from(disp)), to);
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn existing_plt_entries_name_the_slot_loaded_by_their_jump() {
    let entry: [u8; 16] = kani::any();
    let at: u64 = kani::any();
    // Unused tail bytes and the lazy-binding index are immaterial. In each
    // form RIP points just past the displacement, including both prefixes.
    let decoded = match entry {
        [0xff, 0x25, a, b, c, d, ..] => Some((6, [a, b, c, d])),
        [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x25, a, b, c, d, ..] => Some((10, [a, b, c, d])),
        [0xf3, 0x0f, 0x1e, 0xfa, 0x41, 0xbb, _, _, _, _, 0xff, 0x25, a, b, c, d] => Some((16, [a, b, c, d])),
        _ => None,
    };
    let slot = decoded.map(|(end, disp)| at.wrapping_add(end).wrapping_add_signed(i64::from(i32::from_le_bytes(disp))));
    assert_eq!(Machine::X86_64.entry_slot(&entry, at), slot);
}
