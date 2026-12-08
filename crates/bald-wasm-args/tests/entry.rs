use bald_wasm_args::parse;

#[test]
fn last_entry_operand_controls_the_link_and_its_diagnostic() {
    let events: &[(&[&str], Option<&str>)] = &[
        (&["--entry=first"], Some("first")),
        (&["-entry", "second"], Some("second")),
        (&["-e=third"], Some("=third")),
        (&["-efourth"], Some("fourth")),
        (&["-export-dynamic=a=b"], Some("xport-dynamic=a=b")),
        (&["-emit-relocs="], Some("mit-relocs=")),
        (&["-e", "--no-entry"], Some("--no-entry")),
        (&["--entry=λ"], Some("λ")),
        (&["--entry", ""], Some("")),
        (&["--no-entry"], Some("")),
        (&["--export-if-defined", "--no-entry"], None),
    ];
    for (mode, default, reloc) in [
        (&[][..], Some("_start"), false),
        (&["--pie"][..], Some("_start"), false),
        (&["--pie", "--shared", "--no-pie"][..], Some("__wasm_call_ctors"), false),
        (&["-r"][..], None, true),
        (&["--pie", "-r", "--shared", "--no-pie"][..], None, true),
    ] {
        for &(first, a) in events {
            for &(second, b) in events {
                let mut args = vec!["-o", "out.wasm", "in.o"];
                args.extend_from_slice(first);
                args.extend_from_slice(mode);
                args.extend_from_slice(second);
                let result = parse(&args, false);
                match b.or(a) {
                    Some(name) if reloc && !name.is_empty() => {
                        assert_eq!(
                            result.err().unwrap().to_string(),
                            "entry point specified for relocatable output file",
                            "{args:?}"
                        );
                    }
                    explicit => {
                        let expected = explicit.or(default).filter(|name| !name.is_empty());
                        assert_eq!(result.unwrap().unwrap().0.entry.as_deref(), expected, "{args:?}");
                    }
                }
            }
        }
    }
}
