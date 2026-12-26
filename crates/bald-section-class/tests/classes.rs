use bald_elf_abi::Shdr;
use bald_section_class::{
    SHF_GNU_RETAIN, STAPSDT_NOTE, SectionClass, is_pinned, is_pinned_for, keeps_pin_with_script, lld_non_alloc_root,
};

fn shdr(flags: u64) -> Shdr {
    let mut shdr: Shdr = bytemuck::Zeroable::zeroed();
    shdr.sh_type = bald_elf_types::SHT_PROGBITS;
    shdr.sh_flags = flags;
    shdr
}

#[test]
fn replacing_gnu_script_retains_intrinsic_roots_only() {
    for (name, lld_keeps) in [
        (b".ctors".as_slice(), true),
        (b".init".as_slice(), true),
        (b".eh_frame".as_slice(), false),
        // LLD gives this name no pin of its own. An existing pin survives
        // just as it would on any ordinary section.
        (b".eh_frame.part".as_slice(), true),
        // LLD retains constructor arrays by type; this PROGBITS name alone is not a root.
        (b".fini_array".as_slice(), false),
    ] {
        let header = shdr(bald_elf_types::SHF_ALLOC);
        assert!(!keeps_pin_with_script(name, &header, false, false));
        assert!(keeps_pin_with_script(name, &header, false, true));
        assert_eq!(keeps_pin_with_script(name, &header, true, false), lld_keeps);
        assert!(keeps_pin_with_script(name, &shdr(SHF_GNU_RETAIN), false, false));
    }
    // A CIE personality edge is in pre.pinned but is not an implicit root.
    assert!(keeps_pin_with_script(b".text.personality", &shdr(2), false, false));
    let mut array = shdr(2);
    array.sh_type = bald_elf_types::SHT_INIT_ARRAY;
    assert!(!keeps_pin_with_script(b".custom", &array, false, false));
    assert!(keeps_pin_with_script(b".custom", &array, true, false));
    array.sh_type = bald_elf_types::SHT_NOTE;
    assert!(keeps_pin_with_script(b".custom", &array, false, false));
}

#[test]
fn classes_record_merge_and_pinning() {
    use bald_elf_types::{SHF_ALLOC, SHF_MERGE};
    assert!(SectionClass::of(&shdr(SHF_ALLOC | SHF_MERGE)).merge());
    assert!(SectionClass::of(&shdr(SHF_MERGE)).merge());
    assert!(!SectionClass::of(&shdr(SHF_ALLOC)).merge());
    let alloc = shdr(SHF_ALLOC);
    assert!(is_pinned(b".init_array.00099", &alloc));
    assert!(!is_pinned(b".init_arrayx", &alloc));
    assert!(is_pinned(b".jcr", &alloc));
    assert!(!is_pinned(b".jcr.x", &alloc));
    assert!(is_pinned(b".text.f", &shdr(SHF_ALLOC | SHF_GNU_RETAIN)));
    let typed = |sh_type, flags| {
        let mut header = shdr(flags);
        header.sh_type = sh_type;
        header
    };
    use bald_elf_types::{SHF_GROUP, SHT_INIT_ARRAY, SHT_NOTE};
    assert!(is_pinned(b".mynote", &typed(SHT_NOTE, SHF_ALLOC)));
    assert!(!is_pinned(b".mynote", &typed(SHT_NOTE, SHF_ALLOC | SHF_GROUP)));
    assert!(is_pinned(b".myinit", &typed(SHT_INIT_ARRAY, SHF_ALLOC)));
    // LLD personalities root the non-allocated probe note, not other notes.
    assert!(is_pinned_for(STAPSDT_NOTE, &typed(SHT_NOTE, 0), true));
    assert!(lld_non_alloc_root(STAPSDT_NOTE, &typed(SHT_NOTE, 0)));
    assert!(!is_pinned_for(b".note.other", &typed(SHT_NOTE, 0), true));
    assert!(!lld_non_alloc_root(b".note.other", &typed(SHT_NOTE, 0)));
    assert!(!is_pinned_for(STAPSDT_NOTE, &typed(SHT_NOTE, SHF_GROUP), true));
    let class = SectionClass::of(&alloc);
    assert_eq!(class.gc_name(), None);
    assert_eq!(class.with_gc_name(b".init", &alloc).gc_name(), Some((true, false, false)));
    assert_eq!(class.with_gc_name(b".eh_frame.x", &alloc).gc_name(), Some((false, true, false)));
    assert_eq!(class.with_gc_name_for(b".eh_frame.x", &alloc, true).gc_name(), Some((false, false, false)));
    assert_eq!(class.with_gc_name_for(b".eh_frame", &alloc, true).gc_name(), Some((false, true, false)));
    assert_eq!(class.with_gc_name(b".eh_frame_hdr", &alloc).gc_name(), Some((false, false, false)));
    assert_eq!(class.with_gc_name(b".sframe", &alloc).gc_name(), Some((false, false, true)));
}
