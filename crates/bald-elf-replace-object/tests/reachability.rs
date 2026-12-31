use bald_elf_replace_elf::Unreadable;
use bald_elf_replace_object::{Object, empty};

#[test]
fn rejects_invalid_local_section_before_live_roots() {
    let mut bytes = empty().to_vec();
    bytes[70..72].copy_from_slice(&0x800du16.to_le_bytes());
    let error =
        bald_test_support_par::par(|par| Object::parse(par, &bytes)).err().expect("invalid local symbol accepted");
    assert!(error.contains("section index 32781 exceeds 4 sections"));
}

#[test]
fn the_empty_object_defines_nothing() {
    let object = bald_test_support_par::par(|par| Object::parse(par, empty())).unwrap();
    assert_eq!(object.symbols.len(), 1);
    assert_eq!(object.section_name(1), b".symtab");
}

#[test]
fn a_missing_table_is_empty_but_a_truncated_or_misbound_table_declines_collection() {
    let mut object = bald_test_support_par::par(|par| Object::parse(par, empty())).unwrap();
    let visit = |object: &Object<'_>| {
        let mut count = 0;
        bald_test_support_par::par(|par| {
            object.visit_relocations(par, 0, |_| {
                count += 1;
                Ok::<_, Unreadable>(())
            })
        })
        .map(|()| count)
    };
    assert_eq!(visit(&object), Ok(0));
    object.relocations[0] = Some(3);
    let table = &mut object.elf.sections[3];
    table.kind = bald_elf_types::SHT_RELA;
    table.link = 1;
    table.entsize = 24;
    table.offset = 64;
    table.size = 24;
    assert_eq!(visit(&object), Ok(1));
    object.elf.sections[3].size = 23;
    assert_eq!(visit(&object), Err(Unreadable));
    object.elf.sections[3].size = 24;
    object.elf.sections[3].link = 2;
    assert_eq!(visit(&object), Err(Unreadable));
}
