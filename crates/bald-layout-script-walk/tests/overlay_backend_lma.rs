mod support;

use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::LinkerMade;
use bald_output_section_bits::BackendMetadata;
use support::{WalkOptions, script_section, walk};

#[test]
fn empty_backend_after_overlay_keeps_aligned_history_for_overlapping_data() {
    // GNU ld oracle: data ending at/before the aligned empty anchor resets
    // its LMA; overlapping it retains the normally aligned overlay history.
    for (data_size, expected) in [(1, 0x20005), (3, 0x20005), (4, 0x110d), (8, 0x110d), (16, 0x110d)] {
        let script = bald_script_parse::parse_linking_for(
                "SECTIONS { . = 0x1000; .text : { *(.text) } OVERLAY 0x20000 : AT(0x1100) { .o1 { *(.ov1) } .o2 { *(.ov2) } } .data : { *(.data) } }",
                None, false, false).unwrap().sections.unwrap();
        let mut outputs: Vec<_> = [
            (b".text".as_slice(), 1, 6, 1, 1),
            (b".o1", 3, 6, 1, 1),
            (b".o2", 5, 6, 1, 1),
            (b".rela.dyn", 0, 2, 4, 8),
            (b".data", data_size, 3, 1, 1),
            (b".got", 0, 3, 1, 8),
        ]
        .into_iter()
        .map(|(name, size, flags, sh_type, align)| {
            let mut output = script_section(&script, name, flags, sh_type, size, align);
            if output.script_command.is_none() {
                output.backend_metadata = BackendMetadata::generated(align, true);
            }
            output
        })
        .collect();
        let generated = [
            LinkerMade {
                sh_type: 4,
                name: b".rela.dyn",
                id: Some(OutputSectionId::from_u32(3)),
                size: 0,
                align: 8,
                flags: 2,
            },
            LinkerMade {
                sh_type: 1,
                name: b".got",
                id: Some(OutputSectionId::from_u32(5)),
                size: 0,
                align: 8,
                flags: 3,
            },
        ];
        let order: Vec<_> = (0..6).map(OutputSectionId::from_u32).collect();
        walk(
            &mut outputs,
            &script,
            &order,
            &[1, 2, 3, 3, 4, 4],
            WalkOptions {
                headerless: false,
                always_made: &[(b".rela.dyn", 2), (b".got", 3)],
                linker_made: &generated,
                ..WalkOptions::default()
            },
        );
        assert_eq!(outputs[4].addr, 0x20005);
        assert_eq!(outputs[4].lma.get(), expected, "data size {data_size}");
    }
}
