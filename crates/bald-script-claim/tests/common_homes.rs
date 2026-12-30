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

/// Of thousands of rules that each name a file, the first that takes its commons.
#[test]
fn homes_among_the_rules_of_many_files() {
    let rules: String = (0..600)
        .map(|i| {
            let file = match i % 5 {
                0 => format!("*unit{}.o", i % 90),
                1 => format!("dir/unit{}.o", i % 70),
                2 => format!("EXCLUDE_FILE(*unit{}.o) *t{}.o", i % 7, i % 50),
                3 => format!("*:unit{}.o", i % 20),
                _ => format!("*[t]{i}.o"),
            };
            let flags = ["", "", "INPUT_SECTION_FLAGS(!SHF_WRITE) "][i % 3];
            format!(".o{i} : {{ {flags}{file}(.bss.x COMMON) }} ")
        })
        .collect();
    for lld in [false, true] {
        for last in ["*(COMMON)", "*(EXCLUDE_FILE(*unit88.o) COMMON)", "*(.bss)"] {
            let text = format!("SECTIONS {{ {rules} .last : {{ {last} }} }}");
            let script = bald_script_parse::parse_linking_for(&text, None, false, lld).unwrap().sections.unwrap();
            // GNU ld gives what no rule takes to the first that spells `COMMON`, whatever file that names.
            if last == "*(.bss)" {
                let home = script.common_home("other.o".into());
                let first = script.commands()[0].input_specs().next().unwrap().rank;
                let left = matches!(home, Some(bald_script_sections::Place::Into { rank, .. }) if rank == first);
                assert_eq!(left, !lld);
                assert_eq!(CommonHomes::new(&script, &|_| false).of("other.o".into()), home);
            }
            let gone = |command: usize| command.is_multiple_of(11);
            let homes = CommonHomes::new(&script, &gone);
            for unit in 0..100 {
                let name = format!("dir/unit{unit}.o");
                let first = |gone: &dyn Fn(usize) -> bool| {
                    script.commands().iter().enumerate().filter(|(at, _)| !gone(*at)).find_map(|(_, command)| {
                        let takes = |spec: &&bald_script_sections::InputSpec| {
                            spec.common
                                && spec.matches_common_file(name.as_str().into())
                                && spec.matches_flags(script.common_flags())
                        };
                        command.input_specs().find(takes).map(|spec| spec.rank)
                    })
                };
                let rank = |place| match place {
                    Some(bald_script_sections::Place::Into { rank, .. }) => Some(rank),
                    _ => None,
                };
                let found = rank(script.common_place_for(Some(name.as_str().into())));
                assert_eq!(found, first(&|_| false), "{name} {last}");
                if let Some(expected) = first(&gone) {
                    assert_eq!(rank(homes.of(name.as_str().into())), Some(expected), "{name} {last}");
                }
            }
        }
    }
}
