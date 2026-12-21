use bald_address_domains::FileOffset;
use bald_elf_abi::Rela;
use bald_elf_types::{Arch, SHT_PROGBITS, SHT_RELA};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::OutputRelocationSection;
use bald_output_synthetic::write_auxiliary;
use bald_test_support_output_section::section;

#[test]
fn large_tables_keep_record_order_and_target_byte_order_across_chunks() {
    // A one-MiB chunk ends inside a 24-byte ELF64 Rela. Include a short
    // final chunk and leave sentinels at either end of the destination.
    let count = (4 << 20) / 24 + 3;
    let size = count * 24;
    let sections = [
        section(b".debug_info", 0, SHT_PROGBITS, count * 8, 8, 0),
        OutputSection { offset: FileOffset::new(8), ..section(b".rela.debug_info", 0, SHT_RELA, size, 8, 0) },
    ];
    let tables = [OutputRelocationSection {
        section: OutputSectionId::from_u32(1),
        target: OutputSectionId::from_u32(0),
        entries: (0..count).map(|i| Rela { r_offset: i * 8, r_info: (i << 32) | 1, r_addend: -(i as i64) }).collect(),
    }];
    for arch in [Arch::X86_64, Arch::Ppc64Be] {
        let mut bytes = vec![0xa5; size as usize + 16];
        bald_test_support_par::par(|par| write_auxiliary(par, &mut bytes, arch, &sections, &tables, &[])).unwrap();
        let end = bytes.len() - 8;
        assert_eq!(&bytes[..8], &[0xa5; 8]);
        assert_eq!(&bytes[end..], &[0xa5; 8]);
        let encode = if arch.big_endian() { u64::to_be_bytes } else { u64::to_le_bytes };
        for (row, entry) in bytes[8..end].as_chunks::<24>().0.iter().zip(&tables[0].entries) {
            assert_eq!(row[..8], encode(entry.r_offset));
            assert_eq!(row[8..16], encode(entry.r_info));
            assert_eq!(row[16..], encode(entry.r_addend as u64));
        }
    }
}
