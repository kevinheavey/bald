use super::{SectionNames, section_names};

#[test]
fn section_plan_borrows_one_name_table_including_extended_indices() {
    for name in [b"foo", b"bar"] {
        for indices in [None, Some(2)] {
            let names = SectionNames {
                bytes: name.to_vec(),
                offsets: vec![0],
                symtab: Some(1),
                strtab: Some(2),
                symtab_shndx: indices,
                shstrtab: 0,
            };
            let plan = names.headers(11, 3, false);
            assert_eq!(plan.shstrtab, name);
            assert!(std::ptr::eq(plan.shstrtab, names.bytes.as_slice()));
            assert!(std::ptr::eq(plan.name_offsets, names.offsets.as_slice()));
            assert_eq!(plan.symtab_shndx.map(|table| table.name), indices);
            assert_eq!(plan.shstrtab_off, if indices.is_some() { 24 } else { 11 });
            assert_eq!(plan.shoff, if indices.is_some() { 32 } else { 16 });
        }
    }
    let stripped = section_names(&[], &[], false);
    let plan = stripped.headers(0, 0, true);
    assert_eq!(plan.shoff, 0);
    assert!(plan.symtab_name.is_none() && plan.strtab_name.is_none() && plan.symtab_shndx.is_none());
}
