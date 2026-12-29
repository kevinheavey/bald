use bald_script_claim::{Claim, Discards, FileClaims};

const FILES: usize = 1000;

fn parse(body: &str, lld: bool) -> bald_script_sections::Sections {
    bald_script_parse::parse_linking_for(&format!("SECTIONS {{ {body} }}"), None, false, lld).unwrap().sections.unwrap()
}

/// A file's sections all tried the rules of every other file, which took a
/// link of `FILES` files with a rule each to `FILES` times its sections.
#[test]
fn the_rules_of_other_files_are_tried_once() {
    let rules: String = (0..FILES).map(|i| format!(".o{i} : {{ d/{i}.o(.text .text.* .data.?) }} ")).collect();
    for lld in [false, true] {
        let script = parse(&format!("{rules} /DISCARD/ : {{ *(EXCLUDE_FILE(d/7.o) .text.x9*) }}"), lld);
        for file in ["d/7.o", "d/999.o", "other.o"] {
            let mut claims = FileClaims::new(&script, file.into());
            for section in 0..FILES {
                let name = format!(".text.x{section}");
                assert_eq!(claims.place(name.as_bytes(), 6), script.place(file, name.as_bytes(), 6), "{file} {name}");
            }
            assert!(claims.tried() < 8 * FILES, "{file}: {} rules tried", claims.tried());
        }
    }
}

/// Which conditional descriptions a section meets, and what a script discards,
/// asked for one file with rules that name others.
#[test]
fn other_questions_about_a_file_try_the_rules_of_others_once() {
    let rules: String = (0..FILES)
        .map(|i| {
            let only = ["", "ONLY_IF_RO", "ONLY_IF_RW"][i % 3];
            format!(".o{} : {only} {{ d/{}.o(.text.x{}* .data.?) }} ", i % 50, i % 100, i % 7)
        })
        .collect();
    for lld in [false, true] {
        let script =
            parse(&format!("{rules} /DISCARD/ : {{ d/7.o(.text.x5*) *(.text.x6*) }} .text : {{ *(.text*) }}"), lld);
        let discards = Discards::new(&script).unwrap();
        for file in ["d/7.o", "d/99.o", "other.o"] {
            let (mut met, mut gone) = (FileClaims::new(&script, file.into()), FileClaims::new(&script, file.into()));
            for section in 0..FILES {
                let (name, flags) = (format!(".text.x{section}"), 6 + section as u64 % 2);
                let name = name.as_bytes();
                assert_eq!(met.constrained_matches(name, flags), script.constrained_matches(file, name, flags));
                assert_eq!(discards.contains_in(&mut gone, name, flags), discards.contains(file, name, flags));
            }
            assert!(met.tried().max(gone.tried()) < 16 * FILES, "{file}: {} {}", met.tried(), gone.tried());
        }
    }
}

/// Long lists of excluded files, before a rule's file and on its section
/// patterns, say the same of each section of a file as they do of one alone.
#[test]
fn long_exclusion_lists_hold_for_every_section_of_a_file() {
    let list: String = (0..FILES).map(|i| format!("*q{i}.o ")).collect();
    for lld in [false, true] {
        let script = parse(
            &format!(
                ".a : {{ *(EXCLUDE_FILE({list}) .text.a* EXCLUDE_FILE(*q3.o {list}) .text.b* .text.c*) }}
                 .b : {{ EXCLUDE_FILE({list}) *(.text.x*) }} .c : {{ *(.text*) }}"
            ),
            lld,
        );
        for (file, home) in [("d/q7.o", ".c"), ("d/other.o", "")] {
            let mut claims = FileClaims::new(&script, file.into());
            for section in 0..FILES {
                let kind = ["a", "b", "c", "x"][section % 4];
                let name = format!(".text.{kind}{section}");
                let place = claims.place(name.as_bytes(), 6);
                assert_eq!(place, script.place(file, name.as_bytes(), 6), "{file} {name}");
                let own = if kind == "x" { ".b" } else { ".a" };
                // LLD's exclusions hold for the patterns up to the next ones.
                let expected = if home.is_empty() || kind == "c" && !lld { own } else { home };
                let Some(bald_script_sections::Place::Into { name: found, .. }) = place else { panic!("{name}") };
                assert_eq!(found, expected.as_bytes(), "{file} {name}");
            }
        }
    }
}
