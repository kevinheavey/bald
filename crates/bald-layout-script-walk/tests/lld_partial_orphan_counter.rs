mod support;

use bald_address_domains::Lma;
use bald_layout_merge_types::OutputSectionId;
use bald_output_section_bits::HostedInputs;
use support::{WalkOptions, script_section, walk};

#[test]
fn lld_partial_orphans_do_not_replace_the_script_location_counter() {
    for (lld, partial, expected) in [(true, true, 0x1000), (true, false, 0x1003), (false, true, 3)] {
        let script = bald_script_parse::parse_linking_for(
            "SECTIONS { . = 0x1000; .text : { *(.text) } . = 0; marker = .; .after : { BYTE(0x42) } }",
            None,
            false,
            lld,
        )
        .unwrap()
        .sections
        .unwrap();
        let mut outputs: Vec<_> =
            [(b".orphan".as_slice(), 3, 2), (b".text".as_slice(), 4, 6), (b".after".as_slice(), 1, 2)]
                .into_iter()
                .map(|(name, size, flags)| {
                    let mut output = script_section(&script, name, flags, 1, size, 1);
                    output.inputs = if name == b".after" { HostedInputs::NONE } else { HostedInputs::MERGED };
                    output
                })
                .collect();
        let mut order = [OutputSectionId::from_u32(0), OutputSectionId::from_u32(1), OutputSectionId::from_u32(2)];
        let anchors = if lld && partial {
            bald_layout_script_order::relocatable_order(&script, &outputs, &mut order)
        } else {
            vec![0, 1, 4]
        };
        walk(
            &mut outputs,
            &script,
            &order,
            &anchors,
            WalkOptions { relocatable: partial, lld, ..WalkOptions::demand_paged_lld() },
        );
        assert_eq!(outputs[1].addr, expected, "lld={lld}, partial={partial}");
        assert_eq!(outputs[1].lma, Lma::new(expected));
    }
}
