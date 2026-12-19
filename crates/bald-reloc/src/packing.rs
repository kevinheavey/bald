use super::{Deletions, relr_packability_changed};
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

#[test]
fn relr_recount_requires_one_site_row_per_file() {
    let deleted = Deletions::default();
    assert!(!relr_packability_changed(&[], &[], &deleted).unwrap());
    assert!(relr_packability_changed(&[], &[vec![]], &deleted).unwrap());
}

#[cfg(kani)]
fn any_arch() -> Arch {
    match kani::any::<u8>() {
        0 => Arch::X86_64,
        1 => Arch::Aarch64,
        2 => Arch::Riscv64,
        3 => Arch::X86,
        4 => Arch::Riscv32,
        5 => Arch::Sh4,
        6 => Arch::Arm,
        7 => Arch::S390x,
        8 => Arch::LoongArch64,
        9 => Arch::LoongArch32,
        10 => Arch::Ppc64,
        11 => Arch::Ppc64V1,
        12 => Arch::Sparc64,
        13 => Arch::M68k,
        14 => Arch::Aarch64Be,
        15 => Arch::ArmBe,
        16 => Arch::Riscv64Be,
        17 => Arch::Riscv32Be,
        18 => Arch::Sh4Be,
        19 => Arch::Ppc32,
        _ => Arch::Ppc64Be,
    }
}

// Given a live base-relative reference, compare both production paths to
// the ABI field numbers and alignment rules. One completed deletion can
// realize every valid cumulative prefix length at this query. This does
// not prove prefix construction for an arbitrary number of edits.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn relative_site_partition_after_relaxation() {
    use super::{RelativeRecord, relative_record, relr_candidate};

    let arch = any_arch();
    let (lld, active, tagged): (bool, bool, bool) = kani::any();
    let (kind, start, count): (u32, u32, u32) = kani::any();
    let (base, offset, natural): (u64, u64, u64) = kani::any();
    kani::assume(start <= u32::MAX - count);
    let end = u64::from(start) + u64::from(count);
    let expected_offset = if end <= offset { offset - u64::from(count) } else { offset };
    kani::assume(base <= u64::MAX - expected_offset);
    let expected_address = base + expected_offset;
    let mapped = SectionDels::try_new(vec![(start, count)]).unwrap().remap(InputOffset(offset)).get();
    assert!(mapped == expected_offset);

    let mut output = section(b".data", SHF_ALLOC, SHT_PROGBITS, 1024, 8, 0);
    let subalign = match kani::any::<u8>() {
        0 => Some(1),
        1 => Some(2),
        2 => Some(4),
        _ => None,
    };
    if let Some(cap) = subalign {
        output.script_input_policy.cap_subalign(cap);
    }
    let pack = if subalign.is_some() || kani::any() {
        relr_section::<true>(&output, natural)
    } else {
        relr_section::<false>(&output, natural)
    };
    let mask = if unaligned_dynamic_word(arch, lld, 1) { arch.word_size() - 1 } else { 1 };
    let collected = if active { relr_candidate(arch, lld, kind, tagged, (pack, base, mapped, mask)) } else { None };
    let record = relative_record(arch, lld, kind, (&output, natural), (mapped, base + mapped), active && !tagged);

    let power64 = matches!(arch, Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1);
    let sparc = arch == Arch::Sparc64;
    let typed = sparc && matches!(kind & 255, 3 | 23)
        || !lld && power64 && matches!(kind, 1 | 3..=6 | 39..=42 | 56 | 57 | 110 | 111 | 128..=131 | 136..=139);
    let unaligned = (sparc || power64 && !lld) && !expected_address.is_multiple_of(8)
        || arch == Arch::Ppc32 && !lld && !expected_address.is_multiple_of(4);
    let expected = active
        && !tagged
        && !typed
        && !unaligned
        && !(arch == Arch::X86_64 && kind == 10)
        && subalign.unwrap_or(natural) >= 2
        && base.is_multiple_of(2)
        && expected_offset.is_multiple_of(2);
    assert!(collected.is_some() == expected);
    let mut sites = super::packed::Sites::default();
    sites.push(collected);
    let addresses = sites.finish();
    assert!(addresses.len() == usize::from(expected));
    if expected {
        assert!(addresses[0] == expected_address);
    }
    assert!((record == RelativeRecord::Packed) == expected);
    assert!((record == RelativeRecord::Typed) == typed);
    assert!((record == RelativeRecord::Unaligned) == (!typed && unaligned));
    assert!((record == RelativeRecord::Ordinary) == (!typed && !unaligned && !expected));

    let aligned = active && !tagged && pack && expected_address.is_multiple_of(8) && base.is_multiple_of(8);
    kani::cover!(aligned && arch == Arch::Ppc64 && kind == 1 && typed, "GNU ADDR32 only in RELA");
    kani::cover!(aligned && arch == Arch::Ppc64Be && kind == 4 && typed, "GNU ADDR16_LO retains type");
    kani::cover!(aligned && arch == Arch::Ppc64V1 && kind == 38 && expected, "ELFv1 ADDR64 packed");
    kani::cover!(aligned && sparc && kind == 23 && typed, "SPARC UA32 retains type");
    kani::cover!(
        active
            && !tagged
            && pack
            && sparc
            && lld
            && kind == 32
            && base.is_multiple_of(8)
            && expected_offset % 8 == 2
            && record == RelativeRecord::Unaligned,
        "LLD SPARC UA64 stays out of RELR"
    );
    kani::cover!(active && unaligned && arch == Arch::Ppc32 && expected_address.is_multiple_of(2), "GNU UA32");
    kani::cover!(expected && lld && power64 && kind == 38 && !expected_address.is_multiple_of(8), "LLD even word");
    kani::cover!(active && tagged && arch == Arch::Aarch64 && !expected, "tagged global");
    kani::cover!(expected && expected_address > u64::from(u32::MAX) && end <= offset && count > 255, "large deletion");
}

fn check_got(addend: i64, local: bool, resolver: bool) {
    use bald_got_types::{GotEntry, GotTable, GotTarget};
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

// Take the interned slot and binding facts as given. Native coverage
// above exercises the actual addend table and its address lookup.
#[cfg(kani)]
#[kani::proof]
fn addended_got_slots_keep_their_base_relocation() {
    use bald_got_types::GotTarget;
    use bald_input_types::{FileId, GlobalId, SymbolId};

    let (base, offset, addend): (u64, u64, i64) = kani::any();
    kani::assume(base <= u64::MAX - offset);
    let (local, address, resolver, eligible): (bool, bool, bool, bool) = kani::any();
    let target = if local {
        GotTarget::Local(FileId::from_u32(kani::any()), SymbolId::from_u32(kani::any()))
    } else {
        GotTarget::Global(GlobalId::from_u32(kani::any()))
    };
    let slot = address.then_some(bald_got_types::AddressEntry { target, addend });
    let collected =
        super::relr_got_site(slot, (base, offset), |t| t == target && resolver, |t| t == target && eligible);
    let expected = address && eligible && !(resolver && addend == 0);
    assert!(collected == expected.then_some(base + offset));
    kani::cover!(expected && addend == 8 && local && !resolver, "local address plus eight");
    kani::cover!(expected && addend < 0 && !local, "negative global addend");
    kani::cover!(expected && resolver, "addended companion to an IFUNC resolver");
    kani::cover!(!expected && address && eligible && resolver, "unaddended IFUNC resolver");
}
