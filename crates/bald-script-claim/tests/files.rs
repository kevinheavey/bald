use bald_script_claim::{Claim, FileClaims};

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
