use bald_script_claim::{Claim, Discards, NameFilter};
use bald_script_sections::Place;

/// The filter may only say no where the full search does.
#[test]
fn the_discard_filter_agrees_with_the_full_search() {
    let names: [&[u8]; 9] =
        [b".text", b".text.unlikely.f", b".note", b".note.x", b".notes", b".comment", b".c", b"", b"odd"];
    for (body, some) in [
        (".text : { *(.text .text.*) }", false),
        (".text : { *(.text .text.*) } /DISCARD/ : { *(.note.*) *(.comment) }", true),
        // The first description that matches keeps the section.
        (".keep : { *(.note.x) } /DISCARD/ : { *(.note*) }", true),
        ("/DISCARD/ : { *(*) } .text : { *(.text) }", true),
        ("/DISCARD/ : { *([.]c*) }", true),
    ] {
        for lld in [false, true] {
            let script = bald_script_parse::parse_linking_for(&format!("SECTIONS {{ {body} }}"), None, false, lld)
                .unwrap()
                .sections
                .unwrap();
            let discards = Discards::new(&script);
            assert_eq!(discards.is_some(), some, "{body}");
            for name in names {
                let expected = script.place("a.o", name, 2) == Some(Place::Discard);
                assert_eq!(discards.is_some_and(|d| d.contains("a.o", name, 2)), expected, "{body} {name:?}");
            }
        }
    }
}

#[test]
fn the_constraint_filter_passes_every_name_a_constrained_output_takes() {
    let body = ".eh_frame : ONLY_IF_RO { *(.eh_frame) *(.eh_*.x) } .data : { *(.data*) } \
                .eh_frame : ONLY_IF_RW { *(.eh_frame) } .odd : ONLY_IF_RW { *([.]q) }";
    for (body, wild) in [(body, true), (body.split(" .odd").next().unwrap(), false)] {
        let script = bald_script_parse::parse_linking_for(&format!("SECTIONS {{ {body} }}"), None, false, false)
            .unwrap()
            .sections
            .unwrap();
        let names = NameFilter::constrained(&script);
        for name in [&b".eh_frame"[..], b".eh_f.x", b".data", b".data.x", b".q", b".text"] {
            if script.constrained_matches("a.o", name, 3).is_some() {
                assert!(names.may_match(name), "{name:?}");
            }
        }
        // A pattern that starts with a wildcard could match any name.
        assert_eq!(names == NameFilter::ANY, wild);
    }
}
