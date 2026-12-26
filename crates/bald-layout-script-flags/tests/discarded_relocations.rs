use bald_layout_script_flags::{input_relocations_discarded, relocations_discarded_in};
use bald_script_claim::{Claim, FileClaims};
use bald_script_sections::{Command, Place, Sections};

fn parse(body: &str, lld: bool) -> Sections {
    bald_script_parse::parse_linking_for(&format!("SECTIONS {{ {body} }}"), None, false, lld).unwrap().sections.unwrap()
}

/// `/DISCARD/`, or a NOLOAD description with the pattern that claims it.
fn simple(script: &Sections, file: &str, name: &[u8], flags: u64) -> bool {
    match script.place(file, name, flags) {
        Some(Place::Discard) => true,
        Some(Place::Into { rank, .. }) if flags & 2 != 0 => script.commands().iter().any(|command| {
            command.output().is_some_and(|output| output.noload) && command.input_specs().any(|spec| spec.rank == rank)
        }),
        _ => false,
    }
}

#[test]
fn each_section_is_judged_by_the_description_that_claims_it() {
    let scripts = [
        (false, ".a (NOLOAD) : { *(.a .b) } .b : { *(.b .c) } /DISCARD/ : { *(.c .d) }"),
        (false, ".a : { a.o(.a) } .a (NOLOAD) : { *(.a) } .b : { a.o(.b) } /DISCARD/ : { b.o(.b) }"),
        (true, "CLASS(c) { *(.a .b) } .x (NOLOAD) : { CLASS(c) } .y : { CLASS(c) *(.c) } /DISCARD/ : { *(.d) }"),
        (true, "CLASS(c) { *(.a .b) } .x : { CLASS(c) } .y (NOLOAD) : { CLASS(c) *(.c) } /DISCARD/ : { *(.d) }"),
    ];
    for (lld, body) in scripts {
        let script = parse(body, lld);
        assert!(script.commands().iter().any(|command| matches!(command, Command::Discard(_))));
        for file in ["a.o", "b.o"] {
            let mut claims = FileClaims::new(&script, file.into());
            for name in [b".a", b".b", b".c", b".d", b".e"] {
                for flags in [0, 2, 3] {
                    let expected = simple(&script, file, name, flags);
                    assert_eq!(input_relocations_discarded(&script, file.into(), name, flags), expected, "{body}");
                    assert_eq!(relocations_discarded_in(&mut claims, name, flags), expected, "{body} {name:?}");
                }
            }
        }
    }
}

/// Each section walked over all descriptions, which took minutes.
#[test]
fn many_sections_in_many_descriptions() {
    const COUNT: usize = 200_000;
    let body: String = (0..COUNT).map(|i| format!("s{i} : {{ *(s{i}) }} ")).collect();
    let script = parse(&format!("{body} n (NOLOAD) : {{ *(n) }} /DISCARD/ : {{ *(.comment) }}"), false);
    let mut claims = FileClaims::new(&script, "a.o".into());
    for index in 0..COUNT {
        assert!(!relocations_discarded_in(&mut claims, format!("s{index}").as_bytes(), 3));
    }
    assert!(relocations_discarded_in(&mut claims, b"n", 3));
}
