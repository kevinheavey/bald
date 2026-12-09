use bald_elf_replace_object::{Group, Object, empty};
use bald_elf_types::SHF_LINK_ORDER;

#[test]
fn closure_follows_groups_and_reverse_link_order_transitively() {
    let mut object = Object::parse(empty()).unwrap();
    object.elf.sections = vec![bald_elf_replace_elf::Section::default(); 6];
    object.elf.sections[3].flags = SHF_LINK_ORDER;
    object.elf.sections[3].link = 2;
    object.elf.sections[4].flags = SHF_LINK_ORDER;
    object.elf.sections[4].link = 3;
    object.groups = vec![Group { signature: b"g", comdat: true, members: vec![1, 2] }];
    object.group_of = vec![None, Some(0), Some(0), None, None, None];
    object.relocations = vec![None; 6];
    assert_eq!(object.live([1], &|_| false), [false, true, true, true, true, false]);
    assert_eq!(object.live([1], &|i| i == 3), [false, true, true, false, false, false]);
}

#[test]
fn rejects_invalid_local_section_before_live_roots() {
    let mut bytes = empty().to_vec();
    bytes[70..72].copy_from_slice(&0x800du16.to_le_bytes());
    let error = Object::parse(&bytes).err().expect("invalid local symbol accepted");
    assert!(error.contains("section index 32781 exceeds 4 sections"));
}

#[test]
fn the_empty_object_defines_nothing() {
    let object = Object::parse(empty()).unwrap();
    assert_eq!(object.symbols.len(), 1);
    assert_eq!(object.section_name(1), b".symtab");
}

#[test]
fn a_missing_table_is_empty_but_a_truncated_or_misbound_table_declines_collection() {
    let mut object = Object::parse(empty()).unwrap();
    let visit = |object: &Object<'_>| {
        let mut count = 0;
        object
            .visit_relocations(0, |_| {
                count += 1;
                Some(())
            })
            .map(|()| count)
    };
    assert_eq!(visit(&object), Some(0));
    object.relocations[0] = Some(3);
    let table = &mut object.elf.sections[3];
    table.kind = bald_elf_types::SHT_RELA;
    table.link = 1;
    table.entsize = 24;
    table.offset = 64;
    table.size = 24;
    assert_eq!(visit(&object), Some(1));
    object.elf.sections[3].size = 23;
    assert_eq!(visit(&object), None);
    object.elf.sections[3].size = 24;
    object.elf.sections[3].link = 2;
    assert_eq!(visit(&object), None);
}
