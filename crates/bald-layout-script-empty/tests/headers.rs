use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_empty::headers::{by_command, lld_empty_header, update_output};
use bald_layout_script_types::{OutSecs, ScriptSecPlan};
use bald_output_section_bits::BackendMetadata;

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
fn repeated_class_keeps_its_header_and_is_a_real_predecessor() {
    let script = bald_script_parse::parse_linking_for(
        "SECTIONS { .data : { *(.data) } .class2 : { } .tail : { } }",
        None,
        false,
        true,
    )
    .unwrap()
    .sections
    .unwrap();
    let mut out = OutSecs::default();
    let data = out.get_script_sec(b".data", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 0);
    out.secs[data].inputs.add_ordinary();
    let class = out.get_script_sec(b".class2", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 1);
    out.secs[class].align = 8;
    out.secs[class].backend_metadata = BackendMetadata::metadata(8, false);
    let tail = out.get_script_sec(b".tail", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 2);
    let by = by_command(&out.secs);
    lld_empty_header(&plan(class), &mut out.secs, &[], &script, (&[], &by, &mut (0..0)));
    assert_eq!(out.secs[class].flags, SHF_ALLOC | SHF_EXECINSTR);
    assert_eq!(out.secs[class].align, 8);
    let by = by_command(&out.secs);
    lld_empty_header(&plan(tail), &mut out.secs, &[], &script, (&[], &by, &mut (0..0)));
    assert_eq!(out.secs[tail].flags, SHF_ALLOC);
}

#[test]
fn data_only_info_does_not_replace_the_last_real_host() {
    let script = bald_script_parse::parse_linking_for(
        "SECTIONS { .text : { *(.text) } .info (INFO) : { BYTE(1) } .tail : { } }",
        None,
        false,
        true,
    )
    .unwrap()
    .sections
    .unwrap();
    let mut out = OutSecs::default();
    let text = out.get_script_sec(b".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 0);
    out.secs[text].inputs.add_ordinary();
    let info = out.get_script_sec(b".info", SHF_WRITE, SHT_PROGBITS, 1);
    out.secs[info].size = 1;
    let tail = out.get_script_sec(b".tail", SHF_WRITE, SHT_PROGBITS, 2);
    let by = by_command(&out.secs);
    lld_empty_header(&plan(info), &mut out.secs, &[], &script, (&[], &by, &mut (0..0)));
    assert!(!out.secs[info].backend_metadata.produced());
    let by = by_command(&out.secs);
    lld_empty_header(&plan(tail), &mut out.secs, &[], &script, (&[], &by, &mut (0..0)));
    assert_eq!(out.secs[tail].flags, SHF_ALLOC);
}

#[test]
fn insert_uses_real_predecessor_including_builtin_outputs() {
    let script = bald_script_parse::parse_linking_for(
        "SECTIONS { .heap (NOLOAD) : { . += 64; } } INSERT AFTER .data;",
        None,
        false,
        true,
    )
    .unwrap()
    .sections
    .unwrap();
    let mut out = OutSecs::default();
    let ro = out.get_sec(b".rodata", SHF_ALLOC, SHT_PROGBITS);
    out.secs[ro].inputs.add_ordinary();
    let data = out.get_sec(b".data", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS);
    out.secs[data].inputs.add_ordinary();
    let heap = out.get_script_sec(b".heap", SHF_ALLOC, SHT_PROGBITS, 0);
    for (order, flags) in [([ro, data, heap], SHF_ALLOC | SHF_WRITE), ([ro, heap, data], SHF_ALLOC)] {
        lld_empty_header(&plan(heap), &mut out.secs, &[], &script, (&order, &[], &mut (0..0)));
        assert_eq!(out.secs[heap].flags, flags);
        assert_eq!(out.secs[heap].sh_type, bald_elf_types::SHT_NOBITS);
    }
}

#[test]
fn many_empty_outputs_find_the_predecessor_a_whole_search_finds() {
    // `.sN` for even N have data, but only from the second round on.
    let count = 40;
    let text: String = (0..count).map(|n| format!(".s{n} : {{ *(.s{n}) }} ")).collect();
    let script = bald_script_parse::parse_linking_for(&format!("SECTIONS {{ {text} }}"), None, false, true)
        .unwrap()
        .sections
        .unwrap();
    let mut out = OutSecs::default();
    let sections: Vec<_> = (0..count)
        .map(|n| {
            let write = if n % 4 == 0 { SHF_WRITE } else { 0 };
            out.get_script_sec(format!(".s{n}").as_bytes(), SHF_ALLOC | write, SHT_PROGBITS, n)
        })
        .collect();
    let by = by_command(&out.secs);
    let mut passed = 0..0;
    // Forwards, then in an order that jumps back and forth.
    let orders = [(0..count).collect::<Vec<_>>(), (0..count).map(|n| n * 27 % count).collect()];
    for (round, order) in orders.iter().enumerate() {
        for &n in order {
            let size = if round == 1 && n % 2 == 0 { 8 } else { 0 };
            let mut expected = out.secs.clone();
            let neighbours = (0, &[][..], &by[..], &mut (0..0));
            update_output(&plan(sections[n]), &mut expected, size, &[], (false, true), &script, neighbours);
            let neighbours = (0, &[][..], &by[..], &mut passed);
            update_output(&plan(sections[n]), &mut out.secs, size, &[], (false, true), &script, neighbours);
            for (section, expected) in out.secs.iter().zip(&expected) {
                assert_eq!((section.flags, section.sh_type), (expected.flags, expected.sh_type), "{round} {n}");
            }
        }
        if round == 0 {
            assert_eq!(passed, 0..count - 1);
        }
    }
}
