use bald_script_parse::parse_linking_for;

#[test]
fn files_that_include_the_next_one_twice_are_limited() {
    for lld in [false, true] {
        for (depth, accepted) in [(10, true), (60, false)] {
            let load = |path: &std::path::Path| {
                let index: u32 = path.to_str().unwrap().parse().unwrap();
                let next = index + 1;
                Ok(if index == depth { "x = 1;".into() } else { format!("INCLUDE {next} INCLUDE {next}") }.into_bytes())
            };
            let parsed = parse_linking_for("INCLUDE 1", Some(&load), false, lld);
            match parsed {
                Ok(_) => assert!(accepted),
                Err(error) => assert!(!accepted && error.to_string().contains("too many INCLUDEd files"), "{error}"),
            }
        }
    }
}
