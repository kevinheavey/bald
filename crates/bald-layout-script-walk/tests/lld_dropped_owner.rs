mod support;

use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::LinkerMade;
use bald_output_section_bits::{BackendMetadata, HostedInputs};
use bald_script_env::SectionRef;
use bald_script_expr::eval::SymbolSection;
use support::{WalkOptions, script_section, walk};

#[test]
fn absent_backend_keeps_previous_owner_but_real_empty_and_retained_outputs_own_dot() {
    for (body, ordinary, referenced, owner) in [
        ("*(.got.plt)", false, false, 0),
        ("KEEP(*(.got.plt))", false, false, 0),
        ("*(.got.plt)", true, false, 1),
        ("marker = .;", false, false, 1),
        ("*(.got.plt)", false, true, 1),
    ] {
        let query = if referenced { "probe = ADDR(.gap);" } else { "" };
        let script = bald_script_parse::parse_linking_for(
            &format!("SECTIONS {{ .text 0x10000 : {{ *(.text) }} .gap : {{ {body} }} . = ALIGN(0x1000); after = .; {query} .tail : {{ *(.tail) }} }}"),
            None, false, true,
        ).unwrap().sections.unwrap();
        let mut outputs: Vec<_> = [(b".text".as_slice(), 16, 6), (b".gap", 0, 3), (b".tail", 4, 2)]
            .into_iter()
            .enumerate()
            .map(|(index, (name, size, flags))| {
                let mut output = script_section(&script, name, flags, 1, size, 1);
                assert!(output.script_command.is_some());
                if index == 1 {
                    output.backend_metadata = BackendMetadata::generated(8, true);
                    if !ordinary {
                        output.inputs = HostedInputs::NONE;
                    }
                }
                output
            })
            .collect();
        let order = [OutputSectionId::from_u32(0), OutputSectionId::from_u32(1), OutputSectionId::from_u32(2)];
        let anchors: Vec<_> =
            outputs.iter().map(|output| i64::from(output.script_command.unwrap().get() - 1)).collect();
        let generated = [LinkerMade { sh_type: 1, name: b".got.plt", id: Some(order[1]), size: 0, align: 8, flags: 3 }];
        let pass = walk(
            &mut outputs,
            &script,
            &order,
            &anchors,
            WalkOptions {
                headers_size: 0,
                always_made: &[(b".got.plt", 3)],
                linker_made: &generated,
                ..WalkOptions::demand_paged_lld()
            },
        );
        assert_eq!(pass.symbols[b"after".as_slice()], 0x11000);
        assert_eq!(
            pass.symbol_sections[b"after".as_slice()],
            SymbolSection::BodyDot(SectionRef::Output(owner)),
            "body={body} ordinary={ordinary} referenced={referenced}"
        );
    }
}
