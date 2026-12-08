#![cfg(kani)]

use bald_elf_replace_reloc::{Context, Target, apply};
use bald_elf_types::{R_X86_64_64, R_X86_64_PC32, R_X86_64_PLT32};

/// Independent ELF64 RELA specification. The loader interprets a signed displacement
/// relative to P and the absolute word relative to zero. Keep both guard bytes observable.
fn reference(mut bytes: [u8; 10], kind: u32, target: u64, place: u64, addend: i64) -> Option<[u8; 10]> {
    let value = target.wrapping_add_signed(addend);
    if kind == R_X86_64_64 {
        bytes[1..9].copy_from_slice(&value.to_le_bytes());
    } else {
        let displacement = value.wrapping_sub(place) as i32;
        if place.wrapping_add_signed(i64::from(displacement)) != value {
            return None;
        }
        bytes[1..5].copy_from_slice(&displacement.to_le_bytes());
    }
    Some(bytes)
}

fn kind() -> u32 {
    match kani::any::<u8>() % 3 {
        0 => R_X86_64_PC32,
        1 => R_X86_64_PLT32,
        _ => R_X86_64_64,
    }
}

/// One arbitrary field of one arbitrary object. A retained object keeps its input and
/// placement. A moved target's exact-name users are adopted. Everything else may change.
fn step<const NEW_KIND: u32>() {
    let edited: bool = kani::any();
    let (old_target, old_place, old_addend) = kani::any();
    let old_kind = if edited { kind() } else { NEW_KIND };
    let old_input = kani::any();
    let Some(mut image) = reference(old_input, old_kind, old_target, old_place, old_addend) else { return };
    let new_target = kani::any();
    // The initial state satisfies the fresh-link invariant. Each step can readopt
    // an unchanged user, including an unrelated one encountered by another closure.
    let adopted = edited || old_target != new_target || kani::any();
    let new_kind = NEW_KIND;
    let addend = if edited { kani::any() } else { old_addend };
    let input = if edited { kani::any() } else { old_input };
    let place = if adopted { kani::any() } else { old_place };
    let gold = reference(input, new_kind, new_target, place, addend);
    let patch = if adopted {
        image = input;
        let context = Context { pie: false, shared: false, relax: kani::any(), lld: kani::any(), thread_pointer: None };
        let target = Target { address: new_target, ..Target::default() };
        apply(&mut image, place.wrapping_sub(1), true, (new_kind, 1, addend), &target, &context)
    } else {
        Ok(None)
    };
    assert_eq!(patch.is_ok(), gold.is_some());
    if let Some(expected) = gold {
        assert!(matches!(patch, Ok(None)));
        let byte = kani::any_where(|i: &usize| *i < image.len());
        assert_eq!(image[byte], expected[byte]);
    }
    kani::cover!(!adopted, "unchanged site retained verbatim");
    kani::cover!(!edited && old_target != new_target && patch.is_ok(), "unchanged caller repaired");
    if NEW_KIND != R_X86_64_64 {
        kani::cover!(edited && patch.is_err(), "unrepresentable edit declined");
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn arbitrary_edit_pc32() {
    step::<R_X86_64_PC32>();
}

#[kani::proof]
#[kani::unwind(4)]
fn arbitrary_edit_plt32() {
    step::<R_X86_64_PLT32>();
}

#[kani::proof]
#[kani::unwind(4)]
fn arbitrary_edit_64() {
    step::<R_X86_64_64>();
}
