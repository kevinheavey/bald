use bald_args::parse_with_diagnostics_and_program;
use bald_args_common::InputKind;
use bald_args_diagnostics::Diagnostics;
use std::ffi::OsStr;
use std::ops::ControlFlow;

#[test]
fn strict_gnu_clusters_keep_warning_policy_and_pe_long_option_precedence() {
    for (flag, warnings) in [("-sx", 1), ("-ss", 0)] {
        let diagnostics = Diagnostics::default();
        let ControlFlow::Continue(args) = bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(par, &diagnostics, [flag, "input.o"].into_iter(), Some(OsStr::new("ld")))
        })
        .unwrap() else {
            panic!()
        };
        assert!(args.common.strip_all);
        assert_eq!(diagnostics.warnings(), warnings);
    }
    let ControlFlow::Continue(args) =
        crate::support::driver("ld", ["-m", "i386pep", "-disable-nxcompat", "-heap", "0x200000", "input.o"]).unwrap()
    else {
        panic!()
    };
    assert!(!args.pe.header.nx_compat);
    assert_eq!(args.pe.header.heap_reserve, 0x200000);
    for (program, flag) in [("ld", "-sLfoo"), ("ld.lld", "-sx"), ("ld", "-sectcreate")] {
        assert!(crate::support::driver(program, [flag, "input.o"]).is_err(), "{program} {flag}");
    }
}

#[test]
fn native_separator_keeps_literal_files_but_strict_gnu_discards_the_tail() {
    for (program, count) in [("bald", 3), ("ld", 1)] {
        let ControlFlow::Continue(args) =
            crate::support::driver(program, ["input.o", "--", "--not-an-option", "tail.o"]).unwrap()
        else {
            panic!()
        };
        assert_eq!(args.common.inputs.len(), count);
        assert!(matches!(&args.common.inputs[0].kind, InputKind::File(name) if name == "input.o"));
        if count == 3 {
            assert!(matches!(&args.common.inputs[1].kind, InputKind::File(name) if name == "--not-an-option"));
            assert!(matches!(&args.common.inputs[2].kind, InputKind::File(name) if name == "tail.o"));
        }
    }
}

#[cfg(unix)]
#[test]
fn gnu_discarded_native_tail_is_accounted_without_weakening_operand_validation() {
    use bald_native_argv::transport;
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;
    let tail = OsString::from_vec(b"-ignored-\xff.o".to_vec());
    let argv = transport(vec!["input.o".into(), "--".into(), tail]);
    let ControlFlow::Continue(args) = crate::support::driver("ld", argv.iter().map(String::as_str)).unwrap() else {
        panic!()
    };
    assert_eq!(args.common.inputs.len(), 1);
    for option in ["-e", "--library"] {
        let operand = OsString::from_vec(b"invalid-operand-\xff".to_vec());
        let argv = transport(vec![option.into(), operand, "input.o".into(), "--".into(), "ignored.o".into()]);
        assert!(crate::support::driver("ld", argv.iter().map(String::as_str)).is_err(), "{option}");
    }
}

#[test]
fn an_output_value_equal_to_the_separator_leaves_the_next_switch_visible() {
    use std::path::Path;
    for program in ["bald", "ld", "ld.bfd"] {
        for output in ["-o", "--output"] {
            let ControlFlow::Continue(args) =
                crate::support::driver(program, [output, "--", "-shared", "input.o", "--"]).unwrap()
            else {
                panic!("{program} {output}")
            };
            assert_eq!(args.common.output, Path::new("--"), "{program} {output}");
            assert!(args.common.shared);
            assert_eq!(args.common.inputs.len(), 1);
        }
    }
}

#[test]
fn a_second_separator_is_literal_and_cannot_change_the_file_settings() {
    for program in ["bald", "ld", "ld.bfd"] {
        let ControlFlow::Continue(args) = crate::support::driver(
            program,
            ["--whole-archive", "first.o", "--", "--no-whole-archive", "--", "-shared", "last.o"],
        )
        .unwrap() else {
            panic!("{program}")
        };
        assert!(!args.common.shared);
        let names: Vec<_> = args
            .common
            .inputs
            .iter()
            .map(|file| {
                assert!(file.direct && file.whole_archive && !file.script_applied);
                let InputKind::File(path) = &file.kind else { panic!() };
                path.as_ref()
            })
            .collect();
        if program == "bald" {
            assert_eq!(names, ["first.o", "--no-whole-archive", "--", "-shared", "last.o"]);
        } else {
            assert_eq!(names, ["first.o"]);
        }
    }
}

#[cfg(unix)]
#[test]
fn a_native_separator_preserves_the_order_of_mixed_path_encodings() {
    use bald_native_argv::transport;
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;
    let tail = OsString::from_vec(b"-option-\xff.o".to_vec());
    let argv = transport(vec!["--".into(), "-shared".into(), tail.clone(), "input.o".into()]);
    let ControlFlow::Continue(args) = crate::support::driver("bald", argv.iter().map(String::as_str)).unwrap() else {
        panic!()
    };
    assert!(!args.common.shared);
    let inputs = &args.common.inputs;
    assert_eq!(inputs.len(), 3);
    assert!(matches!(&inputs[0].kind, InputKind::File(name) if name == "-shared"));
    assert!(matches!(&inputs[1].kind, InputKind::NativeFile(path) if path == &tail));
    assert!(matches!(&inputs[2].kind, InputKind::File(name) if name == "input.o"));
}
