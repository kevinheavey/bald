use super::FileBackedSection;
use bald_address_domains::FileOffset;
use bald_elf_types::SHT_NOBITS;
use bald_layout_merge_types::OutputSection;
use bald_layout_section_init::empty_section;

fn arbitrary_section() -> OutputSection {
    let mut section = empty_section(b"", 0, kani::any());
    section.offset = FileOffset::new(kani::any());
    section.size = kani::any();
    section
}

#[kani::proof]
fn only_sections_with_file_bytes_can_claim_a_range() {
    let section = arbitrary_section();
    assert_eq!(FileBackedSection::new(&section).is_some(), section.sh_type != SHT_NOBITS);
}

#[kani::proof]
fn retained_prefix_matches_the_full_precision_record_extent() {
    let section = arbitrary_section();
    let Some(writer) = FileBackedSection::new(&section) else { return };
    let (count, file_end): (u64, u64) = kani::any();
    // Prefix retention is selected only for ELF64, whose RELA records are 24 bytes.
    let stride = bald_elf_types::Arch::X86_64.reloc_entry_size();
    let bytes = u128::from(count) * u128::from(stride);
    let start = section.offset.get();
    let end = u128::from(start) + bytes;
    let actual = writer.prefix(count, stride as usize, file_end);
    assert_eq!(actual.is_ok(), bytes <= u128::from(section.size) && end <= u128::from(file_end));
    if let Ok(range) = actual {
        assert_eq!(range, (start, end as u64));
    }
}

#[kani::proof]
fn retained_unwind_matches_the_full_precision_subrange() {
    let section = arbitrary_section();
    let Some(writer) = FileBackedSection::new(&section) else { return };
    let (base, size, file_end): (u64, u64, u64) = kani::any();
    let start = u128::from(section.offset.get()) + u128::from(base);
    let end = start + u128::from(size);
    let actual = writer.unwind(base, size, file_end);
    assert_eq!(
        actual.is_ok(),
        u128::from(base) + u128::from(size) <= u128::from(section.size) && end <= u128::from(file_end)
    );
    if let Ok(range) = actual {
        assert_eq!(range, (size != 0).then_some((start as u64, end as u64)));
    }
}
