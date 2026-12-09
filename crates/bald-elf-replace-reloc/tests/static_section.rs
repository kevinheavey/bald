#![cfg(kani)]

use bald_elf_replace_elf::Rela;
use bald_elf_replace_reloc::{Context, Target, apply};
use bald_elf_types::{R_X86_64_64, R_X86_64_PC32, R_X86_64_PLT32};

/// A raw ELF64 RELA row. Its symbol index, place and addend may be invalid for
/// the current plan. Both the raw field order and the expected stored value
/// come from the ELF ABI, independently of the production decoder and writer.
fn row(kind: u32, symbol: u32, offset: u64, addend: i64) -> Rela {
    let mut bytes = [0; 24];
    bytes[..8].copy_from_slice(&offset.to_le_bytes());
    bytes[8..12].copy_from_slice(&kind.to_le_bytes());
    bytes[12..16].copy_from_slice(&symbol.to_le_bytes());
    bytes[16..].copy_from_slice(&addend.to_le_bytes());
    Rela::read(&bytes, 0).unwrap()
}

fn check<const KIND: u32>() {
    let (base, symbol, offset, addend, at): (u64, u32, u64, i64, usize) = kani::any();
    let input: [u8; 12] = kani::any();
    kani::assume(at < input.len());
    let addresses: [Option<u64>; 2] = kani::any();
    let targets = addresses.map(|address| address.map(|address| Target { address, ..Target::default() }));
    let mut bytes = input;
    let context = Context { pie: false, shared: false, relax: kani::any(), lld: kani::any(), thread_pointer: None };
    let parsed = row(KIND, symbol, offset, addend);
    let result = parsed.resolve(&targets).and_then(|((kind, field, add), target)| {
        // Prove the decoded opcode before specializing the writer call so
        // the solver can discard unrelated relocation kinds immediately.
        assert!(kind == KIND);
        apply(&mut bytes, base, true, (KIND, field, add), &target, &context).ok()
    });
    let width = if KIND == R_X86_64_64 { 8 } else { 4 };
    let expected = addresses.get(symbol as usize).copied().flatten().and_then(|address| {
        if offset > input.len() as u64 - width {
            return None;
        }
        let target = address.wrapping_add_signed(addend);
        let place = base.wrapping_add(offset);
        let value = if KIND == R_X86_64_64 {
            target
        } else {
            let low = target.wrapping_sub(place) as i32;
            if place.wrapping_add_signed(i64::from(low)) != target {
                return None;
            }
            u64::from(low as u32)
        };
        Some(if (offset..offset + width).contains(&(at as u64)) {
            (value >> ((at as u64 - offset) * 8)) as u8
        } else {
            input[at]
        })
    });
    assert!(result.is_some() == expected.is_some());
    assert!(bytes[at] == expected.unwrap_or(input[at]));
    assert!(result.flatten().is_none());
    kani::cover!(result.is_some() && symbol == 1 && bytes[at] != input[at], "second symbol supplies written byte");
    kani::cover!(
        result.is_none() && offset == u64::MAX && addresses[0].is_some() && symbol == 0,
        "maximal offset rejected"
    );
    kani::cover!(result.is_none() && symbol == 0 && addresses[0].is_none() && offset == 0, "missing target rejected");
}

#[kani::proof]
#[kani::unwind(16)]
fn raw_static_section_pc32() {
    check::<R_X86_64_PC32>()
}

#[kani::proof]
#[kani::unwind(16)]
fn raw_static_section_plt32() {
    check::<R_X86_64_PLT32>()
}

#[kani::proof]
#[kani::unwind(16)]
fn raw_static_section_64() {
    check::<R_X86_64_64>()
}
