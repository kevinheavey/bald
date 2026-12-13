use bald_elf_abi::Shdr;
use bald_input_relocations::RelaTables;
use bald_input_storage::LinkStorage;
use bald_input_types::{ComdatGroup, NAME_SHARDS, ObjectFile};

// Only the section count and the COMDAT membership matter after resolution.
fn file<'a>(storage: &'a LinkStorage, sections: &'a [Shdr], comdat_groups: &'a [ComdatGroup<'a>]) -> ObjectFile<'a> {
    ObjectFile {
        name: "gc.o",
        storage,
        sections,
        data: &[],
        cache_record: None,
        e_machine: 62,
        elf32: false,
        big_endian: false,
        e_flags: 0,
        origin: Default::default(),
        name_flags: Default::default(),
        section_features: Default::default(),
        common_storage: None,
        has_deplibs: false,
        attributes_section: None,
        shstrtab: &[],
        symbols: &[],
        strtab: &[],
        shndx_ext: &[],
        first_global: 0,
        relas: RelaTables::empty(),
        lazy_relas: &[],
        alloc_rela_count: 0,
        comdat_groups,
        comdat_order: &[],
        comdat_offsets: &[0; NAME_SHARDS + 1],
        comdat_bytes: &[],
        gsym_meta: &[],
        sec_name_lens: &[],
        sec_class: &[],
        copied_bytes: 0,
        section_sizes: Default::default(),
        merge_bytes: 0,
        versioned_globals: false,
        symbol_features: Default::default(),
        has_merge_symbol: false,
        may_have_link_order: false,
        unknown_alloc_type: false,
        link_order_sections: &[],
        version_codes: &[],
        place_hints: &[],
        decompressed: None,
    }
}
