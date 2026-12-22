use super::{Deletions, relr_coordinates, relr_section};
use bald_elf_types::{Arch, R_X86_64_32, R_X86_64_64, SHF_ALLOC, SHT_PROGBITS};
use bald_layout_placement::{InputOffset, SectionDels};
use bald_reloc::{relr_input_packable, relr_packability_changed, relr_word_site, unaligned_dynamic_word};
use bald_test_support_output_section::section;

// One untagged, base-relative PIE data reference after a prefix deletion.
// Binding is given. Compare the collector's section and site decisions with
// the RELA writer's combined coordinates and with independent arithmetic.
fn check(shift: u8, offset: u8, removed: u8, natural: u64, cap: Option<u64>, narrow: bool) -> bool {
    let base = 0x1000 + u64::from(shift);
    let mut output = section(b".data", SHF_ALLOC, SHT_PROGBITS, 1024, 8, 0x1000);
    if let Some(align) = cap {
        output.script_input_policy.set_subalign(Some(align));
    }
    let edits = SectionDels::try_new(vec![(0, u32::from(removed))]).unwrap();
    let mapped = edits.remap(InputOffset(u64::from(offset))).get();
    let address = base + mapped;
    let arch = Arch::X86_64;
    let kind = if narrow { R_X86_64_32 } else { R_X86_64_64 };
    let eligible =
        if cap.is_some() { relr_section::<true>(&output, natural) } else { relr_section::<false>(&output, natural) };
    let mask = if unaligned_dynamic_word(arch, true, 1) { 7 } else { 1 };
    let collected = relr_word_site(arch, kind) && relr_coordinates(eligible, mapped, address, mask);
    let retained = !relr_word_site(arch, kind) || !relr_input_packable(&output, natural, mapped | address);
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

#[test]
fn relr_recount_requires_one_site_row_per_file() {
    let deleted = Deletions::default();
    assert!(!relr_packability_changed(&[], &[], &deleted).unwrap());
    assert!(relr_packability_changed(&[], &[vec![]], &deleted).unwrap());
}

fn check_got(addend: i64, local: bool, resolver: bool) {
    use bald_got_key::{GotEntry, GotTarget};
    use bald_got_types::GotTable;
    use bald_input_types::{FileId, GlobalId, SectionRelocationId, SymbolId};

    let file = FileId::from_u32(0);
    let target =
        if local { GotTarget::Local(file, SymbolId::from_u32(3)) } else { GotTarget::Global(GlobalId::from_u32(3)) };
    let mut got = GotTable::new(Arch::Aarch64);
    let entry = GotEntry::AddrAt(file, SectionRelocationId::from_usize_unchecked(1, 2));
    got.add_address_at(entry, target, addend);
    let collect = |entry| super::relr_got_site(got.address_slot(entry), (0x1000, 16), |_| resolver, |t| t == target);
    assert!(collect(entry) == Some(0x1010));
    assert!(collect(GotEntry::Addr(target)) == (!resolver).then_some(0x1010));
    assert!(collect(GotEntry::TpOff(target)).is_none());
}

#[test]
fn addended_got_slot_survives_relr_collection() {
    check_got(8, true, false);
    check_got(-8, false, true);
}
