use bald_script_claim::Claim;
use bald_script_sections::{Command, Place, Sections};

fn parse(body: &str) -> Sections {
    bald_script_parse::parse_linking_for(&format!("SECTIONS {{ {body} }}"), None, false, false)
        .unwrap()
        .sections
        .unwrap()
}

/// The first description in document order that matches, tried one by one.
fn first<'s>(script: &'s Sections, name: &[u8], flags: u64) -> Option<Place<'s>> {
    script.commands().iter().find_map(|command| {
        let spec = command.input_specs().find(|spec| spec.matches("a.o".into(), name, flags))?;
        Some(match command {
            Command::Output(output) => {
                Place::Into { name: output.name.as_bytes(), rank: spec.rank, sort: spec.sort, keep: spec.keep }
            }
            Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => Place::Discard,
        })
    })
}

#[test]
fn repeated_wildcards_claim_what_the_first_does() {
    let items = [
        "*(.te.a*)",
        "KEEP(*(.te.a*))",
        "*(.te.b* .te.a*)",
        "*(.te.?b)",
        "INPUT_SECTION_FLAGS(SHF_WRITE) *(.te.a*)",
        "INPUT_SECTION_FLAGS(!SHF_WRITE) *(.te.a*)",
        "a.o(.te.a*)",
        "b.o(.te.a*)",
        "*(SORT(.te.a*))",
        "*(*b)",
        "*(*)",
    ];
    let mut state = 1u64;
    let mut random = |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 33) as usize % below
    };
    for _ in 0..2_000 {
        let body: String = (0..1 + random(6))
            .map(|at| {
                let inputs: String = (0..1 + random(3)).map(|_| items[random(items.len())]).collect();
                if random(6) == 0 {
                    format!("/DISCARD/ : {{ {inputs} }} ")
                } else {
                    format!(".o{at} : {{ {inputs} }} ")
                }
            })
            .collect();
        let script = parse(&body);
        for name in [".te.a", ".te.ab", ".te.b", ".te.cb", ".x"] {
            for flags in [2, 3] {
                let name = name.as_bytes();
                assert_eq!(script.place("a.o", name, flags), first(&script, name, flags), "{body}");
            }
        }
    }
}

/// Each section tried the wildcard of every description.
#[test]
fn many_repeated_wildcards_are_tried_once() {
    const COUNT: usize = 50_000;
    let body: String = (0..COUNT).map(|i| format!(".o{i} : {{ *(.text.f{i} .text.b*) }} ")).collect();
    let script = parse(&body);
    assert!((0..COUNT).all(|i| script.place("a.o", format!(".text_f{i}").as_bytes(), 6).is_none()));
    assert_eq!(script.place("a.o", b".text.b1", 6), first(&script, b".text.b1", 6));
}
