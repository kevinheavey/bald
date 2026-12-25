use bald_script_claim::{Claim, CommonHomes};
use bald_script_sections::Command;

#[test]
fn homes_for_many_files_are_those_of_each() {
    let scripts = [
        ".a : { a.o(COMMON) } .b : { *(COMMON) } .c : { b.o(COMMON) }",
        ".a : { a.o(COMMON) } /DISCARD/ : { b.o(COMMON) }",
        ".a : { INPUT_SECTION_FLAGS(SHF_EXECINSTR) *(COMMON) } .b : { b.o(COMMON) }",
        ".a : { INPUT_SECTION_FLAGS(SHF_EXECINSTR) *(COMMON) } .b : { *(EXCLUDE_FILE(b.o) COMMON) }",
        ".a : { *(.bss) }",
    ];
    for body in scripts {
        for lld in [false, true] {
            let text = format!("SECTIONS {{ {body} }}");
            let script = bald_script_parse::parse_linking_for(&text, None, false, lld).unwrap().sections.unwrap();
            let homes = CommonHomes::new(&script, &|_| false);
            for file in ["a.o", "b.o", "c.o"] {
                assert_eq!(homes.of(file.into()), script.common_home(file.into()), "{body} {file}");
            }
        }
    }
    let script = bald_script_parse::parse("SECTIONS { .a : { *(COMMON) } .b : { *(COMMON) } }").unwrap().sections;
    let script = script.unwrap();
    let homes = CommonHomes::new(&script, &|command| command == 0);
    let Command::Output(second) = &script.commands()[1] else { panic!() };
    assert_eq!(second.name.as_bytes(), b".b");
    assert!(
        matches!(homes.of("a.o".into()), Some(bald_script_sections::Place::Into { name, .. }) if name == second.name.as_bytes())
    );
}
