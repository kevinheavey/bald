use bald_address_domains::Lma;
use bald_layout_merge_types::{OutputSection, OutputSectionId, SectionOrigin};
use bald_layout_script_phdr::LldLoadLmas;
use bald_script_sections::{Command, Sections};
use bald_script_symbol_types::snapshots::LoadAnchor;

fn script(phdrs: &str, body: &str) -> Sections {
    bald_script_parse::parse_linking_for(
        &format!("{phdrs} MEMORY {{ ram (rwx) : ORIGIN = 0x400000, LENGTH = 0x1000000 rom : ORIGIN = 0x800000, LENGTH = 0x1000000 }} SECTIONS {{ {body} }}"),
        None, false, true,
    ).unwrap().sections.unwrap()
}

fn output(script: &Sections, command: usize) -> OutputSection {
    let Command::Output(description) = &script.commands()[command] else { panic!() };
    OutputSection {
        script_command: Some(SectionOrigin::command(command)),
        ..bald_test_support_output_section::section(description.name.as_bytes(), 6, 1, 1, 1, 0)
    }
}

#[test]
fn header_at_and_inactive_output_at_do_not_build_section_lma_policy() {
    let script = script(
        "PHDRS { text PT_LOAD AT(0x900000) FLAGS(5); }",
        ".text : { BYTE(1) } :text .unused : AT(0x700000) { *(.absent) }",
    );
    let outputs = [output(&script, 0), output(&script, 1)];
    // The AT description has no materialized output in this walk.
    assert!(LldLoadLmas::new(&script, &outputs, &[OutputSectionId::from_u32(0)], false).unwrap().is_none());
    assert!(
        LldLoadLmas::new(&script, &outputs, &[OutputSectionId::from_u32(0), OutputSectionId::from_u32(1)], false)
            .unwrap()
            .is_some()
    );
}

#[test]
fn output_command_identity_controls_duplicate_name_prerequisites() {
    let script =
        script("PHDRS { text PT_LOAD FLAGS(5); }", ".same : { BYTE(1) } :text .same : AT(0x700000) { BYTE(2) } :text");
    let order = [OutputSectionId::from_u32(0)];
    assert!(LldLoadLmas::new(&script, &[output(&script, 0)], &order, false).unwrap().is_none());
    assert!(LldLoadLmas::new(&script, &[output(&script, 1)], &order, false).unwrap().is_some());
}

#[test]
fn section_at_keeps_its_own_load_address_independent_of_header_at() {
    let script = script(
        "PHDRS { text PT_LOAD AT(0x900000) FLAGS(5); }",
        ".text : AT(0x700000) { BYTE(1) } :text .probe : AT(0x900000) { BYTE(2) } :text",
    );
    let outputs = [output(&script, 0), output(&script, 1)];
    let mut policy =
        LldLoadLmas::new(&script, &outputs, &[OutputSectionId::from_u32(0), OutputSectionId::from_u32(1)], false)
            .unwrap()
            .unwrap();
    assert_eq!(
        policy.place(OutputSectionId::from_u32(0), &mut LoadAnchor { vma: 0x400000, lma: Lma::new(0x700000) }, None),
        Lma::new(0x700000)
    );
    // `.probe`'s own AT holds inside the segment, as in GNU ld (LLD #222593).
    assert_eq!(
        policy.place(OutputSectionId::from_u32(1), &mut LoadAnchor { vma: 0x500000, lma: Lma::new(0x900000) }, None),
        Lma::new(0x900000)
    );
}

#[test]
fn load_regions_without_declared_phdrs_need_no_lma_override_policy() {
    let script = script("", ".probe : { BYTE(1) } AT>rom");
    let outputs = [output(&script, 0)];
    let order = [OutputSectionId::from_u32(0)];
    assert!(LldLoadLmas::new(&script, &outputs, &order, false).unwrap().is_none());
}

#[test]
fn segment_adjustment_leaves_the_proposed_overlay_history_intact() {
    let script =
        script("PHDRS { text PT_LOAD FLAGS(5); }", ".text : AT(0x1000) { BYTE(1) } :text .next : { BYTE(2) } :text");
    let outputs = [output(&script, 0), output(&script, 1)];
    let order = [OutputSectionId::from_u32(0), OutputSectionId::from_u32(1)];
    let mut policy = LldLoadLmas::new(&script, &outputs, &order, false).unwrap().unwrap();
    let mut first = LoadAnchor { vma: 0x400000, lma: Lma::new(0x1000) };
    let mut next = LoadAnchor { vma: 0x400040, lma: Lma::new(0x8000) };
    assert_eq!(policy.place(OutputSectionId::from_u32(0), &mut first, None), first.lma);
    assert_eq!(policy.place(OutputSectionId::from_u32(1), &mut next, None), Lma::new(0x1040));
    let mut overlay = bald_script_symbol_types::snapshots::Overlay::default();
    let mut dot = 0;
    bald_layout_script_output::advance_cursor(&mut overlay, &mut dot, Some(9), (next, 8), (true, false)).unwrap();
    assert_eq!(dot, 0x400048);
    assert_eq!(overlay.lma, 0x8008);
}
