#![cfg(kani)]
//! Follow an ordinary PLT32 call into a stripped, sectionless image.
//! The harness supplies one name, a fixed ELF header and the copy schedule.
//! The two providers have identical bodies. Only the address identifies the winner.
use bald_elf_replace_elf::{Rela, Segment, Symbol};
use bald_elf_replace_reloc::{Context, Target, apply};
use bald_elf_replace_spans::cursor::Cursor;
use bald_elf_types::{PF_R, PF_X, PT_LOAD, STB_GLOBAL, STB_WEAK};
use bald_input_types::InputSymbolId;
use bald_resolve_binding::{DefinitionPolicy, select};
use bald_resolve_types::Global;

#[allow(dead_code, reason = "named only by kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

#[allow(dead_code, reason = "named only by kani::stub")]
fn unexpected_full(_: &Cursor, _: u64, _: u64) -> String {
    panic!("three slots must fit")
}

#[kani::proof]
#[kani::stub(Cursor::full, unexpected_full)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(5)]
fn loaded_call_selects_definition() {
    let strong: [bool; 2] = kani::any();
    let mut global = Global::undefined(b"foo");
    for (file, is_strong) in strong.into_iter().enumerate() {
        let mut row = [0; 24];
        row[4] = (if is_strong { STB_GLOBAL } else { STB_WEAK }) << 4;
        row[6] = 1;
        let symbol = Symbol::read(&row, 0).unwrap();
        let collision = select(
            &mut global,
            InputSymbolId::from_usize_unchecked(file, 1),
            symbol.binding(),
            DefinitionPolicy { lld_duplicates: false, allow_multiple_def: false },
            false,
            |_| false,
            |_| {},
        );
        assert!(collision.is_some() == (file == 1 && strong == [true, true]));
        if collision.is_some() {
            kani::cover!(true, "two strong providers collide");
            return;
        }
    }

    // One load, a 64-byte header and a 56-byte program header. Each 8-byte
    // slot holds either a caller or a provider with a variable leading pad.
    let base = (u64::from(kani::any::<u32>()) + 1) << 12;
    let caller_slot = kani::any_where(|s: &usize| *s < 3);
    let prefix: u8 = kani::any::<u8>() & 3;
    let mut code = [0u8; 24];
    let mut cursor = Cursor::new(base, 120, 144).unwrap();
    let mut providers = [0; 2];
    let mut entry = 0;
    for slot in 0..3 {
        let addr = cursor.take(8, 8).unwrap();
        if slot == caller_slot {
            entry = addr;
        } else {
            let target = addr + u64::from(prefix);
            providers[slot - usize::from(slot > caller_slot)] = target;
            code[(target - base - 120) as usize] = 0xc3;
        }
    }
    let winner = global.def.section().unwrap().file.index();
    let target = Target { address: providers[winner], ..Default::default() };
    let other = Target { address: providers[1 - winner], ..Default::default() };
    let flip: bool = kani::any();
    let targets = if flip { [None, Some(other), Some(target)] } else { [None, Some(target), Some(other)] };
    let mut row = [0; 24];
    row[0] = 1;
    row[8] = 4; // R_X86_64_PLT32
    row[12] = if flip { 2 } else { 1 };
    row[16..].copy_from_slice(&(-4i64).to_le_bytes());
    let (field, selected) = Rela::read(&row, 0).unwrap().resolve(&targets).unwrap();
    let context = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
    let mut caller = [0xe8, 0, 0, 0, 0, 0xc3, 0, 0];
    assert!(matches!(apply(&mut caller, entry, true, field, &selected, &context), Ok(None)));
    let at = (entry - base - 120) as usize;
    code[at..at + 8].copy_from_slice(&caller);

    // Serialize the payload separately from the fixed ELF header.
    let mut image = [0u8; 144];
    image[120..].copy_from_slice(&code);
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16] = 2;
    image[18] = 62;
    image[20] = 1;
    image[24..32].copy_from_slice(&entry.to_le_bytes());
    image[32] = 64;
    image[52] = 64;
    image[54] = 56;
    image[56] = 1;
    let size = cursor.next() - base;
    let segment =
        Segment { kind: PT_LOAD, flags: PF_R | PF_X, offset: 0, vaddr: base, filesz: size, memsz: size, align: 4096 };
    image[64..120].copy_from_slice(&segment.encode());

    // Load directly from the wire format, independently of Bald's reader.
    let word = |at: usize| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
    assert!(word(64) == (5u64 << 32) | 1); // PT_LOAD, PF_R | PF_X
    assert!(word(72) == 0 && word(80) == base && word(96) == 144 && word(104) == 144 && word(112) == 4096);
    let map = |addr: u64| {
        let delta = addr.checked_sub(word(80)).unwrap();
        assert!(delta < word(96));
        (word(72) + delta) as usize
    };
    let start = word(24);
    let pc = map(start);
    assert!(pc == 120 + caller_slot * 8 && image[pc] == 0xe8 && image[pc + 5] == 0xc3);
    let displacement = i32::from_le_bytes(image[pc + 1..pc + 5].try_into().unwrap());
    let reached = (start + 5).checked_add_signed(i64::from(displacement)).unwrap();
    // Strong beats weak. The first definition wins a weak tie.
    let index = usize::from(strong[1]);
    let slot = index + usize::from(index >= caller_slot);
    let expected = 120 + 8 * slot + usize::from(prefix);
    assert!(reached == base + expected as u64);
    assert!(map(reached) == expected && image[expected] == 0xc3);
    kani::cover!(strong == [false, false] && displacement < 0, "backward call to first weak provider");
    kani::cover!(strong[1] && flip && displacement > 0, "forward call to later strong provider");
}
