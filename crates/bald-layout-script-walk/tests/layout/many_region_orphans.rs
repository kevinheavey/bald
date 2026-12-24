use crate::support::{WalkOptions, script_section, walk};
use bald_layout_merge_types::OutputSectionId;
use bald_output_section_bits::HostedInputs;

/// LLD places an orphan in the region of the last description it kept. Each
/// orphan of a large link used to look for that description's output section
/// among all of them.
#[test]
fn many_orphans_take_the_region_of_the_last_kept_description() {
    const ORPHANS: usize = 30_000;
    let script = bald_script_parse::parse_linking_for(
        "MEMORY { ROM : ORIGIN = 0x100000, LENGTH = 1M RAM : ORIGIN = 0x400000, LENGTH = 1M }
         SECTIONS { .text : { *(.text) } >ROM .data : { *(.data) } >RAM .more : { *(.more) } >ROM }",
        None,
        false,
        true,
    )
    .unwrap()
    .sections
    .unwrap();
    for (more, hosted) in [(None, false), (Some(0), false), (Some(0), true), (Some(16), true)] {
        let mut outputs =
            vec![script_section(&script, b".text", 6, 1, 16, 1), script_section(&script, b".data", 3, 1, 16, 1)];
        if let Some(size) = more {
            let mut section = script_section(&script, b".more", 3, 1, size, 1);
            if !hosted {
                section.inputs = HostedInputs::NONE;
            }
            outputs.push(section);
        }
        let described = outputs.len();
        for index in 0..ORPHANS {
            outputs.push(script_section(&script, format!(".o{index}").as_bytes(), 3, 1, 8, 1));
        }
        let order: Vec<_> = (0..outputs.len()).map(|n| OutputSectionId::from_u32(n as u32)).collect();
        let last = script.commands().len() as i64 - 1;
        let anchors: Vec<_> = outputs.iter().map(|o| o.script_index().map_or(last, |n| n as i64)).collect();
        walk(&mut outputs, &script, &order, &anchors, WalkOptions { lld: true, ..WalkOptions::default() });
        // `.more` counts if an input section put it in the output.
        let start = if hosted { 0x100010 + more.unwrap() } else { 0x400010 };
        for (index, orphan) in outputs[described..].iter().enumerate() {
            assert_eq!(orphan.addr, start + 8 * index as u64, "{more:?} {hosted} {index}");
        }
    }
}
