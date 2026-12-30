use bald_script_claim::AnySpec;

/// An index finds the specs of many, and trying each those of few.
#[test]
fn many_specs_match_what_each_would() {
    let patterns = ["f$", ".text.f$", ".text.f$*", "*$", ".te*.f$", ".text.f[0-3]$", "?text.f$", ".text.f$ .f$"];
    let files = ["*", "*", "a.o", "EXCLUDE_FILE(a.o) *", "*dir/a.o", "dir/?.o"];
    for count in [1, 32, 33, 400] {
        let body: String = (0..count)
            .map(|i| {
                let sections = patterns[i % patterns.len()].replace('$', &(i % 50).to_string());
                format!("KEEP({}({sections})) ", files[i / 3 % files.len()])
            })
            .collect();
        let text = format!("SECTIONS {{ .text : {{ {body} }} }}");
        let script = bald_script_parse::parse(&text).unwrap().sections.unwrap();
        let specs: Vec<_> = script.commands().iter().flat_map(|command| command.input_specs()).collect();
        assert_eq!(specs.len(), count);
        let any = AnySpec::new(specs.clone());
        for i in 0..60 {
            for head in ["f", ".f", ".text.f", ".text.g", ".text.f1", ".text", ""] {
                let name = format!("{head}{i}");
                for file in ["a.o", "b.o", "dir/a.o", "dir/b.o"] {
                    let each = specs.iter().any(|spec| spec.matches(file.into(), name.as_bytes(), 6));
                    assert_eq!(any.matches(file.into(), name.as_bytes(), 6), each, "{count}: {file} {name}");
                    assert_eq!(any.of_file(file.into()).matches(name.as_bytes(), 6), each, "{count}: {file} {name}");
                    assert!(!each || any.may_match(name.as_bytes()), "{name}");
                }
            }
        }
    }
}
