use bald_wasm_args::parse;
use bald_wasm_output_kind::OutputKind::{Executable, Pie, Relocatable, RelocatableShared, Shared};

#[test]
fn last_entry_operand_controls_the_link_and_its_diagnostic() {
    let events: &[(&[&str], Option<&str>)] = &[
        (&[], None),
        (&["--entry="], Some("")),
        (&["--entry", "-r"], Some("-r")),
        (&["-entry", "--"], Some("--")),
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
    for (mode, default, kind) in [
        (&[][..], Some("_start"), Executable),
        (&["--pie"][..], Some("_start"), Pie),
        (&["--pie", "-no-pie"][..], Some("_start"), Executable),
        (&["--pie", "--shared", "--no-pie"][..], Some("__wasm_call_ctors"), Shared),
        (&["-r"][..], None, Relocatable),
        (&["--pie", "-r", "--shared", "--no-pie"][..], None, RelocatableShared),
    ] {
        for &(first, a) in events {
            for &(second, b) in events {
                let mut args = vec!["-o", "out.wasm", "in.o"];
                args.extend_from_slice(first);
                args.extend_from_slice(mode);
                args.extend_from_slice(second);
                let result = parse(&args, false);
                match b.or(a) {
                    Some(name) if matches!(kind, Relocatable | RelocatableShared) && !name.is_empty() => {
                        assert_eq!(
                            result.err().unwrap().to_string(),
                            "entry point specified for relocatable output file",
                            "{args:?}"
                        );
                    }
                    explicit => {
                        let expected = explicit.or(default).filter(|name| !name.is_empty());
                        let (opts, _) = result.unwrap().unwrap();
                        assert_eq!(opts.module.kind, kind, "{args:?}");
                        assert_eq!(opts.module.entry.as_deref(), expected, "{args:?}");
                    }
                }
            }
        }
    }
}
