use bald_args_common::InputKind;
use std::ops::ControlFlow;

#[test]
fn lld_ignores_empty_standalone_tokens_but_preserves_empty_values() {
    for program in ["ld.lld", "ld.bfd"] {
        let ControlFlow::Continue(args) = crate::support::driver(program, ["", "-rpath", "", "a.o", ""]).unwrap()
        else {
            panic!("unexpected print request")
        };
        let paths: Vec<_> = args
            .common
            .inputs
            .iter()
            .map(|input| match &input.kind {
                InputKind::File(path) => path.as_ref(),
                InputKind::NativeFile(_) | InputKind::ScriptFile(_) | InputKind::Lib(_) | InputKind::Framework(_) => {
                    panic!("expected file")
                }
            })
            .collect();
        assert_eq!(paths, if program == "ld.lld" { vec!["a.o"] } else { vec!["", "a.o", ""] });
        assert_eq!(args.common.rpath, [""]);
    }
}

#[test]
fn lld_link_ignores_empty_positionals_before_its_output_options() {
    for program in ["lld-link", "bald"] {
        let ControlFlow::Continue(args) =
            crate::support::driver(program, ["", "a.obj", "", "/entry:main", "/out:a.exe"]).unwrap()
        else {
            panic!("unexpected print request")
        };
        assert_eq!(args.common.inputs.len(), 1);
        assert!(matches!(&args.common.inputs[0].kind, InputKind::File(path) if path == "a.obj"));
    }
}
