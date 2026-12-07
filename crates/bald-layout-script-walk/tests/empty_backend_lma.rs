mod support;

use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::LinkerMade;
use bald_output_section_bits::BackendMetadata;
use support::{WalkOptions, script_section, walk};

#[test]
fn empty_backend_history_preserves_the_dot_but_updates_the_prior_load_position() {
    for memory in [false, true] {
        for fixed in ["", "0x4000"] {
            let prefix = if memory { "MEMORY { R : ORIGIN = 0x1000, LENGTH = 0x10000 }" } else { "" };
            let region = if memory { ">R" } else { "" };
            let script = bald_script_parse::parse_linking_for(&format!(
                "{prefix} SECTIONS {{ .text 0x1000 : AT(0x2000) {{ *(.text) }} {region} .data {fixed} : {{ *(.data) }} {region} .tail : {{ *(.tail) }} {region} }}"
            ), None, false, false).unwrap().sections.unwrap();
            let mut outputs: Vec<_> = [
                (b".text".as_slice(), 12, 6, 1, 1),
                (b".rela.dyn", 0, 2, 4, 8),
                (b".data", 1, 3, 1, 1),
                (b".got", 0, 3, 1, 8),
                (b".tail", 1, 3, 1, 1),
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
                    id: Some(OutputSectionId::from_u32(1)),
                    size: 0,
                    align: 8,
                    flags: 2,
                },
                LinkerMade {
                    sh_type: 1,
                    name: b".got",
                    id: Some(OutputSectionId::from_u32(3)),
                    size: 0,
                    align: 8,
                    flags: 3,
                },
            ];
            let order: Vec<_> = (0..5).map(OutputSectionId::from_u32).collect();
            walk(
                &mut outputs,
                &script,
                &order,
                &[0, 0, 1, 1, 2],
                WalkOptions {
                    headerless: false,
                    always_made: &[(b".rela.dyn", 2), (b".got", 3)],
                    linker_made: &generated,
                    ..WalkOptions::default()
                },
            );
            let address = if fixed.is_empty() { 0x100c } else { 0x4000 };
            assert_eq!(outputs[2].addr, address);
            // A fixed VMA inherits GNU's prior delta; the empty backend
            // following this section resets the tail's load position.
            assert_eq!(outputs[2].lma.get(), address + if fixed.is_empty() { 0 } else { 0x1000 });
            assert_eq!(outputs[4].addr, address + 1);
            assert_eq!(outputs[4].lma.get(), address + 1);
        }
    }
}
