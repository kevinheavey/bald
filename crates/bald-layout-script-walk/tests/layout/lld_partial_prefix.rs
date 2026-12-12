use crate::support::{self, WalkOptions};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_script_env::SectionRef;
use bald_script_expr::eval::SymbolSection;
use bald_script_sections::Command;
use std::num::NonZeroU32;

#[test]
fn preplacement_dot_values_are_offsets_and_later_reads_follow_the_owner() {
    for (initial, memory) in [(0, false), (0x1000, false), (0, true), (0x1000, true)] {
        let (regions, placement) = if memory {
            // The raw script addresses remain observable even when MEMORY is
            // ignored for -r. A final link cannot fit .text in this region.
            ("MEMORY { ROM (rx) : ORIGIN = 0x8000, LENGTH = 1 }", ">ROM AT>ROM")
        } else {
            ("", "")
        };
        let text = format!(
            "{regions} SECTIONS {{ . = {initial}; before = DEFINED(marker); marker = .; alias = marker; PROVIDE(provided = marker); HIDDEN(hidden = marker); absolute = ABSOLUTE(.); prefix_shifted = ABSOLUTE(.) - 4; seen = DEFINED(marker); .text 0x400000 : {{ *(.text) }} {placement} later = marker; absolute_later = ABSOLUTE(marker); shifted = marker + 4; forced_shifted = ABSOLUTE(marker) - 4; direct_shifted = ABSOLUTE(.) - 4; }}"
        );
        let script = bald_script_parse::parse_linking_for(&text, None, false, true).unwrap().sections.unwrap();
        let command = script.commands().iter().position(|c| matches!(c, Command::Output(_))).unwrap();
        let mut outputs = vec![OutputSection {
            script_command: NonZeroU32::new(command as u32 + 1),
            inputs: bald_output_section_bits::HostedInputs::MERGED,
            ..bald_test_support_output_section::section(b".text", 6, 1, 4, 1, 0)
        }];
        let provided = script.effective_assignments().filter(|a| a.provide).map(|a| a.id).collect();
        let pass = support::walk(
            &mut outputs,
            &script,
            &[OutputSectionId::from_u32(0)],
            &[command as i64],
            WalkOptions { relocatable: true, provided_symbols: Some(&provided), ..WalkOptions::demand_paged_lld() },
        );
        for name in [b"marker".as_slice(), b"alias", b"provided", b"hidden"] {
            assert_eq!(pass.symbols[name], initial);
            assert_eq!(pass.symbol_sections[name], SymbolSection::DotIn(SectionRef::Output(0)));
        }
        assert_eq!(pass.symbols[b"later".as_slice()], initial);
        assert_eq!(pass.symbol_sections[b"later".as_slice()], SymbolSection::DotIn(SectionRef::Output(0)));
        assert_eq!(pass.symbols[b"prefix_shifted".as_slice()], initial.wrapping_sub(4));
        assert_eq!(pass.symbol_sections[b"prefix_shifted".as_slice()], SymbolSection::DotIn(SectionRef::Output(0)));
        assert_eq!(pass.symbols[b"shifted".as_slice()], initial + 4);
        assert_eq!(pass.symbol_sections[b"shifted".as_slice()], SymbolSection::DotIn(SectionRef::Output(0)));
        assert_eq!(pass.symbols[b"forced_shifted".as_slice()], initial.wrapping_sub(4));
        assert_eq!(pass.symbol_sections[b"forced_shifted".as_slice()], SymbolSection::DotIn(SectionRef::Output(0)));
        assert_eq!(pass.symbols[b"direct_shifted".as_slice()], 0x400000);
        assert_eq!(pass.symbol_sections[b"direct_shifted".as_slice()], SymbolSection::Section(SectionRef::Output(0)));
        assert_eq!(pass.symbols[b"absolute_later".as_slice()], initial);
        assert_eq!(pass.symbol_sections[b"absolute_later".as_slice()], SymbolSection::Absolute);
        assert_eq!(pass.symbols[b"absolute".as_slice()], initial);
        assert_eq!(pass.symbol_sections[b"absolute".as_slice()], SymbolSection::Absolute);
        assert_eq!(pass.symbols[b"before".as_slice()], 0);
        assert_eq!(pass.symbols[b"seen".as_slice()], 1);
    }
}
