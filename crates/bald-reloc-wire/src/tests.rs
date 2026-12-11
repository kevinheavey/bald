use super::{Wire, decode_into, swap64, widen32};
use bald_elf_types::{EM_386, EM_ARM, EM_PPC, EM_SH, SHT_REL, SHT_RELA};

fn fields(r: bald_elf_abi::Rela) -> (u64, u64, u64, i64) {
    (r.r_offset, r.r_info >> 32, r.r_info & 0xffff_ffff, r.r_addend)
}

#[test]
fn headers_name_their_forms_and_nothing_else() {
    for (wire, elf32, big) in [
        (Wire::Rel32 { big: false }, true, false),
        (Wire::Rel32 { big: true }, true, true),
        (Wire::Rela32 { big: true }, true, true),
        (Wire::Rela64Big, false, true),
    ] {
        let (kind, size) = wire.header();
        assert_eq!(Wire::of(kind, size, elf32, big), Some(wire));
    }
    // A widened table, a native ELF64 REL and a little-endian ELF64 REL of 24.
    assert_eq!(Wire::of(SHT_RELA, 24, true, false), None);
    assert_eq!(Wire::of(SHT_REL, 16, false, false), None);
    assert_eq!(Wire::of(SHT_REL, 24, false, false), None);
}

#[test]
fn i386_rel_reads_its_addend_from_the_relocated_bytes() {
    let mut entry = Vec::new();
    entry.extend(4u32.to_le_bytes());
    entry.extend(((7u32 << 8) | 2).to_le_bytes()); // R_386_PC32 against symbol 7
    let target = [0, 0, 0, 0, 0xfc, 0xff, 0xff, 0xff];
    assert_eq!(fields(widen32::<false>(EM_386, true, &entry, &target)), (4, 7, 2, -4));
}

#[test]
fn arm_rel_reads_a_word_addend() {
    let mut entry = Vec::new();
    entry.extend(0u32.to_le_bytes());
    entry.extend(((3u32 << 8) | 2).to_le_bytes()); // R_ARM_ABS32
    assert_eq!(fields(widen32::<false>(EM_ARM, true, &entry, &[0x10, 0, 0, 0])), (0, 3, 2, 16));
}

#[test]
fn rela32_takes_the_record_addend_but_sh4_words_take_the_content() {
    let mut entry = Vec::new();
    entry.extend(8u32.to_be_bytes());
    entry.extend(((1u32 << 8) | 1).to_be_bytes());
    entry.extend((-12i32).to_be_bytes());
    assert_eq!(fields(widen32::<true>(EM_PPC, false, &entry, &[])), (8, 1, 1, -12));
    let mut sh = Vec::new();
    sh.extend(0u32.to_le_bytes());
    sh.extend(((1u32 << 8) | 1).to_le_bytes()); // R_SH_DIR32: addend in place
    sh.extend(99i32.to_le_bytes());
    assert_eq!(fields(widen32::<false>(EM_SH, false, &sh, &[5, 0, 0, 0])), (0, 1, 1, 5));
}

#[test]
fn big_endian_rela64_swaps_each_field() {
    let mut entry = Vec::new();
    entry.extend(0x1234u64.to_be_bytes());
    entry.extend(((9u64 << 32) | 22).to_be_bytes());
    entry.extend((-3i64).to_be_bytes());
    assert_eq!(fields(swap64(&entry)), (0x1234, 9, 22, -3));
}

#[test]
fn tables_decode_whole_or_not_at_all() {
    let mut table = Vec::new();
    for offset in [0u32, 4] {
        table.extend(offset.to_le_bytes());
        table.extend(((1u32 << 8) | 1).to_le_bytes());
    }
    let mut out = Vec::new();
    decode_into(Wire::Rel32 { big: false }, EM_386, &table, &[1, 0, 0, 0, 2, 0, 0, 0], &mut out).unwrap();
    assert_eq!(out.iter().map(|r| r.r_addend).collect::<Vec<_>>(), [1, 2]);
    assert!(decode_into(Wire::Rel32 { big: false }, EM_386, &table[..12], &[], &mut out).is_err());
}
