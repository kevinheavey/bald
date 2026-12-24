use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_DYNAMIC, SHT_PROGBITS};
use bald_layout_placement::{LldSegments, Paging, SegmentRules};
use bald_layout_script_regions::{insert_dot, tracks_loads};
use bald_layout_script_state::{PassInputs, ScriptLayoutInputs};
use bald_layout_script_types::OutSecs;
use bald_script_sections::{Command, OutputSection, Sections};
use bald_script_symbol_types::snapshots::LoadTracking;

/// The location counter an LLD `SECTIONS` script (no INSERT, no PHDRS)
/// gives `next` at `dot`, after `previous` ends at 0x760.
fn dot_after(previous: u64, next: u64, dynamic: bool, dot: u64) -> u64 {
    let mut script = Sections::from_parsed(
        vec![Command::Output(Box::new(OutputSection { name: ".text".into(), ..Default::default() }))],
        vec![],
        vec![],
        vec![],
        vec![],
        vec![],
    );
    script.lld = true;
    let mut outputs = OutSecs::default();
    let first = outputs.get_sec_for(b".previous", previous, SHT_PROGBITS, true);
    let second = outputs.get_sec_for(b".next", next, SHT_PROGBITS, true);
    let table = outputs.get_sec_for(b".dynamic", SHF_ALLOC | SHF_WRITE, SHT_DYNAMIC, true);
    outputs.secs[first].flags = previous;
    outputs.secs[second].flags = next;
    (outputs.secs[first].addr, outputs.secs[first].size) = (0x100, 0x660);
    outputs.secs[second].size = 4;
    if !dynamic {
        outputs.secs[table].flags = 0;
    }
    let inputs = PassInputs {
        plan_indices: Default::default(),
        reserved_loads: 0,
        empty_retention: Default::default(),
        layout: ScriptLayoutInputs {
            by_command: &[],
            early_defined: None,
            sections: &script,
            order: &[first, second, table],
            script_dots: &[],
            object_symbols: &Default::default(),
            provided_symbols: &Default::default(),
            base: 0,
            page: 4096,
            segments: SegmentRules {
                separate_code: false,
                lld: LldSegments::when(true, true, Some(false)),
                paging: Paging::Demand,
            },
            headerless: false,
            load_headers: true,
            always_made: &[],
        },
        plans: &[],
        anchors: &[],
        dots: &Default::default(),
        previous_sections: &Default::default(),
        previous_relro_len: None,
        previous_symbols: None,
        headers_size: 64,
        assign_addresses: true,
        relocatable: false,
        lld: true,
        injected_tails: &[],
        linker_made: &[],
        check_sections: true,
    };
    let mut loads = LoadTracking::new(0, tracks_loads(&inputs, &outputs.secs));
    loads.record(first, None, &outputs.secs[first]);
    insert_dot(&inputs, &loads, (&outputs.secs, second.index()), None, dot).unwrap()
}

#[test]
fn a_harmful_permission_change_in_a_dynamic_image_starts_the_next_page() {
    let ro = SHF_ALLOC;
    let rx = SHF_ALLOC | SHF_EXECINSTR;
    let rw = SHF_ALLOC | SHF_WRITE;
    // Code or writable data that would lose its permission starts a new page;
    // read-only data may share a page that gains execute or write permission.
    for (previous, next, expected) in
        [(ro, rx, 0x760), (rx, ro, 0x1760), (rx, rw, 0x1760), (rw, ro, 0x1760), (ro, rw, 0x760), (ro, ro, 0x760)]
    {
        assert_eq!(dot_after(previous, next, true, 0x760), expected, "previous={previous:#x} next={next:#x}");
    }
}

#[test]
fn a_load_already_on_a_later_page_stays() {
    let (ro, rx) = (SHF_ALLOC, SHF_ALLOC | SHF_EXECINSTR);
    assert_eq!(dot_after(ro, rx, true, 0x1000), 0x1000);
    assert_eq!(dot_after(ro, rx, true, 0x2010), 0x2010);
}

#[test]
fn an_image_without_a_dynamic_section_keeps_lld_packing() {
    let (ro, rx) = (SHF_ALLOC, SHF_ALLOC | SHF_EXECINSTR);
    assert_eq!(dot_after(ro, rx, false, 0x760), 0x760);
}
