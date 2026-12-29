//! Relocations that belong together.

use bald_macho_read::pairs::{ExplicitAddend, Pairing, paired_relocations, targets};
use bald_macho_types::{
    ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF, ARM_RELOC_SECTDIFF, ARM64_RELOC_ADDEND,
    ARM64_RELOC_BRANCH26, ARM64_RELOC_SUBTRACTOR, ARM64_RELOC_UNSIGNED, CPU_TYPE_ARM, CPU_TYPE_ARM64, CPU_TYPE_X86_64,
    RelocationInfo, X86_64_RELOC_SUBTRACTOR,
};

fn reloc(kind: u8, symbolnum: u32) -> RelocationInfo {
    RelocationInfo { r_address: 0, r_info: (u32::from(kind) << 28) | (symbolnum & 0x00ff_ffff) }
}

#[test]
fn targets_are_the_entries_the_paired_reader_yields() {
    let relocs: Vec<_> = (0..16).map(|kind| reloc(kind, u32::from(kind) + 1)).collect();
    for cputype in [CPU_TYPE_ARM64, CPU_TYPE_ARM, CPU_TYPE_X86_64, 0] {
        let paired = paired_relocations(&relocs, cputype).map(|paired| (paired.index, paired.reloc));
        assert!(targets(&relocs, cputype).eq(paired), "{cputype}");
    }
}

#[test]
fn folds_addends_and_marks_pairs() {
    let relocs = [
        reloc(ARM64_RELOC_ADDEND, 0x00ff_fff0),
        reloc(ARM64_RELOC_BRANCH26, 1),
        reloc(ARM64_RELOC_SUBTRACTOR, 2),
        reloc(ARM64_RELOC_UNSIGNED, 3),
        reloc(ARM64_RELOC_ADDEND, 0),
        reloc(ARM64_RELOC_BRANCH26, 4),
    ];
    let items: Vec<_> = paired_relocations(&relocs, CPU_TYPE_ARM64).collect();
    assert_eq!(items.len(), 4);
    assert_eq!(items[0].index, 1);
    assert_eq!(items[0].explicit_addend, Some(ExplicitAddend { index: 0, value: -16 }));
    assert_eq!(items[0].pairing, Pairing::Single);
    assert_eq!(items[1].pairing, Pairing::Subtrahend(Some(relocs[3])));
    assert_eq!(items[1].explicit_addend, None);
    assert_eq!(items[2].pairing, Pairing::Minuend);
    assert_eq!(items[3].explicit_addend, Some(ExplicitAddend { index: 4, value: 0 }));
    assert_eq!(items[3].addend(), 0);
}

#[test]
fn x86_has_no_addend_entries() {
    let relocs = [reloc(X86_64_RELOC_SUBTRACTOR, 1), reloc(0, 2), reloc(ARM64_RELOC_ADDEND, 3)];
    let items: Vec<_> = paired_relocations(&relocs, CPU_TYPE_X86_64).collect();
    assert_eq!(items.len(), 3);
    assert_eq!(items[0].pairing, Pairing::Subtrahend(Some(relocs[1])));
    assert_eq!(items[1].pairing, Pairing::Minuend);
    assert_eq!(items[2].pairing, Pairing::Single);
}

#[test]
fn arm_marks_half_and_sectdiff_pairs_without_folding_addends() {
    for first in [ARM_RELOC_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF, ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF] {
        let relocs = [reloc(first, 1), reloc(bald_macho_types::ARM_RELOC_PAIR, 2), reloc(ARM64_RELOC_ADDEND, 3)];
        let items: Vec<_> = paired_relocations(&relocs, CPU_TYPE_ARM).collect();
        assert_eq!(items.len(), 3);
        assert_eq!(items[0].pairing, Pairing::Subtrahend(Some(relocs[1])));
        assert_eq!(items[1].pairing, Pairing::Minuend);
        assert_eq!(items[2].pairing, Pairing::Single);
    }
}

#[test]
fn dangling_subtractor_has_no_minuend() {
    let relocs = [reloc(ARM64_RELOC_SUBTRACTOR, 1)];
    let items: Vec<_> = paired_relocations(&relocs, CPU_TYPE_ARM64).collect();
    assert_eq!(items[0].pairing, Pairing::Subtrahend(None));
}
