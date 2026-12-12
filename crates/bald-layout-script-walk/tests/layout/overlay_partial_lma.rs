use crate::support::{self, WalkOptions};
use bald_address_domains::Lma;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_script_sections::Command;
use std::num::NonZeroU32;

#[test]
fn partial_overlay_load_addresses_follow_each_frontend_phase() {
    for (lld, relocatable, headerless) in
        [(false, false, false), (false, false, true), (false, true, true), (true, true, true)]
    {
        let sections = bald_script_parse::parse_linking_for(
            "SECTIONS { OVERLAY 0x500000 : AT(0x800000) { .one { *(.ov1) } .two { *(.ov2) } } }",
            None,
            false,
            lld,
        )
        .unwrap()
        .sections
        .unwrap();
        let mut outputs: Vec<_> = [(b".one".as_slice(), 3), (b".two".as_slice(), 2)]
            .into_iter()
            .map(|(name, size)| {
                let command = sections
                    .commands()
                    .iter()
                    .position(|command| matches!(command, Command::Output(section) if section.name == name))
                    .unwrap();
                OutputSection {
                    script_command: NonZeroU32::new(command as u32 + 1),
                    ..bald_test_support_output_section::section(name, 2, 1, size, 1, 0)
                }
            })
            .collect();
        support::walk(
            &mut outputs,
            &sections,
            &[OutputSectionId::from_u32(0), OutputSectionId::from_u32(1)],
            &[0, 0],
            WalkOptions { relocatable, lld, base: 0x400000, headerless, ..WalkOptions::default() },
        );
        assert_eq!(outputs[0].lma, Lma::new(if relocatable && lld { 0x500000 } else { 0x800000 }));
        assert_eq!(
            outputs[1].lma,
            Lma::new(if relocatable { 0x500000 } else { 0x800003 }),
            "lld={lld}, relocatable={relocatable}, headerless={headerless}"
        );
    }
}
