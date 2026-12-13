use super::{relr_coordinates, relr_input_packable, relr_section, relr_word_site, unaligned_dynamic_word};
use bald_elf_types::{Arch, R_X86_64_32, R_X86_64_64, SHF_ALLOC, SHT_PROGBITS};
use bald_layout_placement::{InputOffset, SectionDels};
use bald_test_support_output_section::section;

// One untagged, base-relative PIE data reference after a prefix deletion.
// Binding is given. Compare the collector's section and site decisions with
// the RELA writer's combined coordinates and with independent arithmetic.
fn check(shift: u8, offset: u8, removed: u8, natural: u64, cap: Option<u64>, narrow: bool) -> bool {
    let base = 0x1000 + u64::from(shift);
    let mut output = section(b".data", SHF_ALLOC, SHT_PROGBITS, 1024, 8, 0x1000);
    if let Some(align) = cap {
        output.script_input_policy.cap_subalign(align);
    }
    let edits = SectionDels::new(vec![(0, u32::from(removed))]);
    let mapped = edits.remap(InputOffset(u64::from(offset))).get();
    let address = base + mapped;
    let arch = Arch::X86_64;
    let kind = if narrow { R_X86_64_32 } else { R_X86_64_64 };
    let eligible =
        if cap.is_some() { relr_section::<true>(&output, natural) } else { relr_section::<false>(&output, natural) };
    let mask = if unaligned_dynamic_word(arch, true, 1) { 7 } else { 1 };
    let collected = relr_word_site(arch, kind) && relr_coordinates(eligible, mapped, address, mask);
    let retained = !relr_word_site(arch, kind) || !relr_input_packable(&output, natural, mapped | address, 8);
    let expected_offset = u64::from(offset - removed);
    let expected =
        !narrow && cap.unwrap_or(natural) > 1 && expected_offset.is_multiple_of(2) && shift.is_multiple_of(2);
    assert_eq!(mapped, expected_offset);
    assert_eq!(collected, expected);
    assert_ne!(retained, expected);
    collected
}

#[test]
fn deletion_and_script_alignment_change_the_partition() {
    assert!(check(0, 9, 1, 8, None, false));
    assert!(!check(0, 9, 1, 8, Some(1), false));
    assert!(!check(1, 9, 1, 8, None, false));
    assert!(!check(1, 8, 1, 8, None, false));
    assert!(!check(0, 9, 1, 8, None, true));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn remapped_sites_choose_exactly_one_dynamic_table() {
    let (shift, offset, removed, natural, cap, narrow): (u8, u8, u8, u8, u8, bool) = kani::any();
    kani::assume(removed > 0 && offset >= removed && natural <= 3 && cap <= 3);
    let subalign = if cap == 0 { None } else { Some(1u64 << (cap - 1)) };
    let packed = check(shift, offset, removed, 1 << natural, subalign, narrow);
    kani::cover!(packed && offset & 1 != 0, "odd offset becomes even");
    kani::cover!(!packed && !narrow && cap == 1 && natural == 3 && shift == 0 && offset == removed, "SUBALIGN(1)");
    kani::cover!(
        !packed && !narrow && cap == 0 && natural == 3 && shift == 1 && offset - removed == 1,
        "odd offset and even address"
    );
}
