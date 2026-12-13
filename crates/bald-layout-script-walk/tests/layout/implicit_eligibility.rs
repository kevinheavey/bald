use crate::support::{self, WalkOptions};
use bald_layout_merge_types::{OutputSection, OutputSectionId, SectionOrigin};
use bald_script_parse::parse_linking_for;

#[test]
fn fixed_vma_keeps_frontend_memory_eligibility_and_explicit_region_controls() {
    for lld in [false, true] {
        for attributes in ["", "()", "(!)", "(!!)", "(a)"] {
            for fixed in [false, true] {
                for explicit in [false, true] {
                    let expected = match attributes {
                        "()" => false,
                        "(!)" | "(!!)" => lld && explicit,
                        "(a)" => true,
                        _ => explicit || fixed && !lld,
                    };
                    let text = format!(
                        "MEMORY {{ RAM {attributes} : ORIGIN = 0x400000, LENGTH = 0x10000 }} SECTIONS {{ .text {}: {{ *(.text) }} {} }}",
                        if fixed { "0x400000 " } else { "" },
                        if explicit { ">RAM" } else { "" },
                    );
                    let context = format!("lld={lld}, {attributes}, fixed={fixed}, explicit={explicit}");
                    let Ok(parsed) = parse_linking_for(&text, None, false, lld) else {
                        assert!(!expected, "{context}");
                        continue;
                    };
                    let sections = parsed.sections.unwrap();
                    let mut outputs = [OutputSection {
                        script_command: Some(SectionOrigin::command(0)),
                        ..bald_test_support_output_section::section(b".text", 6, 1, 12, 1, 0)
                    }];
                    let result = support::try_walk(
                        &mut outputs,
                        &sections,
                        &[OutputSectionId::from_u32(0)],
                        &[0],
                        WalkOptions { lld, base: 0x400000, headerless: false, ..WalkOptions::default() },
                    );
                    assert_eq!(
                        result.is_ok(),
                        expected,
                        "{context}: {}",
                        result.err().map_or_else(String::new, |e| e.to_string())
                    );
                    if expected {
                        assert_eq!(outputs[0].addr, 0x400000);
                    }
                }
            }
        }
    }
}
