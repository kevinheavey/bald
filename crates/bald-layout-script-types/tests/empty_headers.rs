use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_PROGBITS};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::{OutSecs, ScriptSecPlan};

fn plan(section: OutputSectionId) -> ScriptSecPlan {
    ScriptSecPlan {
        input_policy: 0,
        memory_eligible: true,
        zero_contents: false,
        address_sensitive: false,
        out_sec: section,
        subalign: None,
        items: Vec::new(),
        order_groups: Vec::new(),
    }
}

#[test]
fn script_description_cannot_adopt_a_preserved_comdat_member() {
    use bald_elf_types::SHF_GROUP;
    let mut out = OutSecs::default();
    let grouped = out.add_unique(b"records", SHF_ALLOC | SHF_WRITE | SHF_GROUP, SHT_PROGBITS);
    out.by_name.insert(b"records".as_slice().into(), grouped);
    let ordinary = out.get_script_sec(b"records", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 0);
    assert_ne!(grouped, ordinary);
    assert_eq!(out.secs[grouped].flags, SHF_ALLOC | SHF_WRITE | SHF_GROUP);
    assert_eq!(out.secs[ordinary].flags, SHF_ALLOC | SHF_WRITE);
    assert_eq!(out.by_name[b"records".as_slice()], ordinary);
    assert_eq!(out.get_script_sec(b"records", SHF_ALLOC, SHT_PROGBITS, 0), ordinary);
}

#[test]
fn empty_bss_input_retains_its_storage_after_no_op_alignment() {
    use bald_elf_types::SHT_NOBITS;
    for nonalloc in [false, true] {
        let script = bald_script_parse::parse_linking_for(
            &format!("SECTIONS {{ .bss {} : {{ *(.bss) . = ALIGN(4); }} }}", if nonalloc { "(INFO)" } else { "" }),
            None,
            false,
            true,
        )
        .unwrap()
        .sections
        .unwrap();
        let mut out = OutSecs::default();
        let bss = out.get_script_sec(b".bss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS, 0);
        out.secs[bss].inputs.add_ordinary();
        bald_layout_script_types::update_output_size(&plan(bss), &mut out.secs[bss], 0, &[], false, &script, 0);
        assert_eq!(out.secs[bss].size, 0);
        assert_eq!(out.secs[bss].flags, SHF_WRITE | if nonalloc { 0 } else { SHF_ALLOC });
        assert_eq!(out.secs[bss].sh_type, if nonalloc { SHT_PROGBITS } else { SHT_NOBITS });
    }
}

#[test]
fn gnu_inputless_insert_alignment_keeps_real_padding_and_reservations_allocate() {
    use bald_elf_types::SHT_NOBITS;
    use bald_layout_script_types::{ScriptItem, update_output_size};
    for (statement, item, size) in
        [(". = ALIGN(64);", ScriptItem::Align(64), 16), (". += 16;", ScriptItem::Advance(16), 16)]
    {
        let script =
            bald_script_parse::parse(&format!("SECTIONS {{ .table : {{ {statement} }} }} INSERT AFTER .rodata;"))
                .unwrap()
                .sections
                .unwrap();
        let mut out = OutSecs::default();
        let table = out.get_script_sec(b".table", SHF_ALLOC | SHF_WRITE, SHT_NOBITS, 0);
        let mut body = plan(table);
        body.items.push(item);
        update_output_size(&body, &mut out.secs[table], 16, &[], false, &script, 0);
        assert_eq!(out.secs[table].size, size);
        assert_eq!(out.secs[table].flags & SHF_ALLOC != 0, size != 0);
    }
}
