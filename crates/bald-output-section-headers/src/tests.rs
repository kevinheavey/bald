use super::{SectionNames, Shdr, section_names, shdr_bytes};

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

/// `scripts/crates-aeneas-elf.toml` states this layout for the proofs.
#[test]
fn native_records_are_their_little_endian_fields() {
    let shdr = Shdr {
        sh_name: 0x0102_0304,
        sh_type: 0x0506_0708,
        sh_flags: 0x1112_1314_1516_1718,
        sh_addr: 0x2122_2324_2526_2728,
        sh_offset: 0x3132_3334_3536_3738,
        sh_size: 0x4142_4344_4546_4748,
        sh_link: 0x090a_0b0c,
        sh_info: 0x0d0e_0f10,
        sh_addralign: 0x5152_5354_5556_5758,
        sh_entsize: 0x6162_6364_6566_6768,
    };
    let mut bytes = vec![4, 3, 2, 1, 8, 7, 6, 5];
    for start in [0x11, 0x21, 0x31, 0x41] {
        bytes.extend((start..start + 8).rev());
    }
    bytes.extend([12, 11, 10, 9, 16, 15, 14, 13]);
    for start in [0x51, 0x61] {
        bytes.extend((start..start + 8).rev());
    }
    assert_eq!(shdr_bytes(&[shdr, shdr]), [bytes.clone(), bytes].concat());
}
