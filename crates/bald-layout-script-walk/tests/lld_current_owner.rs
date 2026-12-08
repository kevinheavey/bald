mod support;

use bald_layout_merge_types::OutputSectionId;
use bald_script_env::SectionRef;
use bald_script_expr::eval::SymbolSection;
use support::{WalkOptions, script_section, walk};

#[test]
fn lld_restores_nonalloc_dot_without_restoring_the_current_output_owner() {
    for partial in [false, true] {
        for address in ["", "0x880123"] {
            let text = format!(
                "SECTIONS {{ .text 0x400000 : {{ *(.text) }} .query 0x401000 : {{ BYTE(1); }} .info {address} (INFO) : {{ inside = .; inside_abs = ABSOLUTE(.); BYTE(7); inside_end = .; }} after = .; alias = after; PROVIDE(provided = after); HIDDEN(hidden = after); absolute = ABSOLUTE(.); .tail 0x402000 : {{ BYTE(7); }} tail_end = .; }}"
            );
            let script = bald_script_parse::parse_linking_for(&text, None, false, true).unwrap().sections.unwrap();
            let mut outputs: Vec<_> =
                [(b".text".as_slice(), 12, 6), (b".query", 48, 2), (b".info", 1, 0), (b".tail", 1, 2)]
                    .into_iter()
                    .map(|(name, size, flags)| {
                        let output = script_section(&script, name, flags, 1, size, 1);
                        assert!(output.script_command.is_some());
                        output
                    })
                    .collect();
            let order: Vec<_> = (0..4).map(OutputSectionId::from_u32).collect();
            let anchors: Vec<_> = outputs.iter().map(|o| i64::from(o.script_command.unwrap().get() - 1)).collect();
            let dots = script
                .effective_assignments()
                .filter(|a| a.name.as_bytes().starts_with(b"inside"))
                .map(|a| (a.id, u64::from(a.name == "inside_end")))
                .collect();
            let provided = script.effective_assignments().filter(|a| a.provide).map(|a| a.id).collect();
            let pass = walk(
                &mut outputs,
                &script,
                &order,
                &anchors,
                WalkOptions {
                    dots: Some(&dots),
                    provided_symbols: Some(&provided),
                    relocatable: partial,
                    ..WalkOptions::demand_paged_lld()
                },
            );
            for name in [b"after".as_slice(), b"alias", b"provided", b"hidden"] {
                assert_eq!(pass.symbols[name], 0x401030);
                assert_eq!(
                    pass.symbol_sections[name],
                    SymbolSection::BodyDot(SectionRef::Output(2)),
                    "{}",
                    String::from_utf8_lossy(name)
                );
            }
            // A non-SHF_ALLOC section counts from 0 unless given an address
            // (LLD #202266: LLD counted from 0 anyway).
            let base = if address.is_empty() { 0 } else { 0x880123 };
            assert_eq!(outputs[2].addr, base);
            assert_eq!(pass.symbols[b"inside".as_slice()], base);
            assert_eq!(pass.symbols[b"inside_end".as_slice()], base + 1);
            assert_eq!(pass.symbols[b"inside_abs".as_slice()], base);
            assert_eq!(pass.symbol_sections[b"inside_abs".as_slice()], SymbolSection::Absolute);
            assert_eq!(pass.symbols[b"absolute".as_slice()], 0x401030);
            assert_eq!(pass.symbol_sections[b"absolute".as_slice()], SymbolSection::Absolute);
            assert_eq!(pass.symbols[b"tail_end".as_slice()], 0x402001);
            assert_eq!(pass.symbol_sections[b"tail_end".as_slice()], SymbolSection::BodyDot(SectionRef::Output(3)));
        }
    }
}
