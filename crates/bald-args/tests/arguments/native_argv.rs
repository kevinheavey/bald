#![cfg(unix)]
use bald_args_common::InputKind;
use bald_native_argv::transport;
use std::ffi::OsString;
use std::ops::ControlFlow;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

#[test]
fn native_positional_files_preserve_modes_order_and_valid_decoys() {
    let decoy = "--bald-internal-native-file=ff";
    let argv = transport(vec![
        "--whole-archive".into(),
        OsString::from_vec(b"raw\xff.o".to_vec()),
        "--no-whole-archive".into(),
        "raw�.o".into(),
        "--".into(),
        decoy.into(),
        OsString::from_vec(b"-raw\xc3.o".to_vec()),
    ])
    .unwrap();
    let ControlFlow::Continue(args) =
        bald_test_support_par::par(|par| bald_args::parse(par, argv.iter().map(String::as_str))).unwrap()
    else {
        panic!()
    };
    assert_eq!(args.common.inputs.len(), 4);
    assert!(args.common.inputs[0].whole_archive);
    assert!(!args.common.inputs[1].whole_archive);
    let names: Vec<_> = args
        .common
        .inputs
        .iter()
        .map(|input| match &input.kind {
            InputKind::NativeFile(path) => path.as_os_str().as_bytes(),
            InputKind::File(path) => path.as_bytes(),
            InputKind::ScriptFile(_) | InputKind::Lib(_) | InputKind::Framework(_) => panic!(),
        })
        .collect();
    assert_eq!(names, [b"raw\xff.o".as_slice(), "raw�.o".as_bytes(), decoy.as_bytes(), b"-raw\xc3.o"]);
}

#[test]
fn native_option_operands_reject_before_linking() {
    for option in ["-e", "--library"] {
        let argv = transport(vec![option.into(), OsString::from_vec(b"raw\xff".to_vec()), "entry.o".into()]).unwrap();
        assert!(
            bald_test_support_par::par(|par| bald_args::parse(par, argv.iter().map(String::as_str))).is_err(),
            "{option}"
        );
    }
}

/// GNU ld and ld.lld search a non-UTF-8 `-L` directory, joined or not.
#[test]
fn library_directories_preserve_native_filename_bytes() {
    for argv in
        [vec!["-L".into(), OsString::from_vec(b"raw\xff".to_vec())], vec![OsString::from_vec(b"-Lraw\xff".to_vec())]]
    {
        for program in ["ld.bfd", "ld.lld"] {
            let mut argv = argv.clone();
            argv.push("entry.o".into());
            let argv = transport(argv).unwrap();
            let parsed = bald_test_support_par::par(|par| {
                bald_args::parse_with_diagnostics_and_program(
                    par,
                    &bald_args_diagnostics::Diagnostics::default(),
                    argv.iter().map(String::as_str),
                    Some(std::ffi::OsStr::new(program)),
                )
            });
            let Ok(ControlFlow::Continue(args)) = parsed else { panic!("{program}") };
            let dirs: Vec<_> = args.common.lib_dirs.iter().map(|dir| dir.as_os_str().as_bytes()).collect();
            assert!(dirs.contains(&b"raw\xff".as_slice()), "{program}: {dirs:?}");
        }
    }
}

#[test]
fn primary_output_preserves_native_filename_bytes() {
    for mut argv in [
        vec!["-o".into(), OsString::from_vec(b"raw\xff".to_vec())],
        vec![OsString::from_vec(b"--output=raw\xff".to_vec())],
    ] {
        argv.push("entry.o".into());
        let argv = transport(argv).unwrap();
        let ControlFlow::Continue(args) =
            bald_test_support_par::par(|par| bald_args::parse(par, argv.iter().map(String::as_str))).unwrap()
        else {
            panic!()
        };
        assert_eq!(args.common.output.as_os_str().as_bytes(), b"raw\xff");
    }
}

#[test]
fn normal_utf8_literal_transport_lookalike_is_an_ordinary_file_after_separator() {
    let decoy = "--bald-internal-native-file=ff";
    let ControlFlow::Continue(args) =
        bald_test_support_par::par(|par| bald_args::parse(par, ["--", decoy].into_iter())).unwrap()
    else {
        panic!()
    };
    assert!(matches!(&args.common.inputs[0].kind, InputKind::File(path) if path == decoy));
}

#[test]
fn output_names_that_spell_path_options_leave_the_next_native_input_intact() {
    for name in ["-rpath", "--rpath", "-rpath-link", "--rpath-link", "-oso_prefix", "--"] {
        let native = OsString::from_vec(b"i\xff".to_vec());
        let words = transport(vec!["-o".into(), name.into(), native.clone()]).unwrap();
        let ControlFlow::Continue(args) =
            bald_test_support_par::par(|par| bald_args::parse(par, words.iter().map(String::as_str))).unwrap()
        else {
            panic!()
        };
        assert_eq!(args.common.output.as_os_str(), name);
        assert_eq!(args.common.inputs.len(), 1);
        assert!(matches!(&args.common.inputs[0].kind, InputKind::NativeFile(path) if path.as_os_str() == native));
    }
}

#[test]
fn a_genuine_rpath_still_claims_its_native_value_when_the_entry_is_named_like_an_option() {
    for path in [b"dir\xff".as_slice(), b"-dash\xff", b"@name\xff", b"/OUT:name\xff", b"/DEFAULTLIB:name\xff"] {
        let parse_rpath = |flags: Vec<OsString>| {
            let mut raw = vec!["-e".into(), "-o".into()];
            raw.extend(flags);
            raw.push("input.o".into());
            let words = transport(raw).unwrap();
            let ControlFlow::Continue(args) =
                bald_test_support_par::par(|par| bald_args::parse(par, words.iter().map(String::as_str))).unwrap()
            else {
                panic!()
            };
            assert_eq!(args.common.inputs.len(), 1);
            args.common.rpath.clone()
        };
        let separate = parse_rpath(vec!["-rpath".into(), OsString::from_vec(path.to_owned())]);
        let joined = parse_rpath(vec![OsString::from_vec([b"--rpath=".as_slice(), path].concat())]);
        assert_eq!(separate.len(), 1);
        assert_eq!(separate, joined);
    }
}

#[test]
fn preceding_output_and_separator_claim_the_entire_native_word() {
    for word in
        [b"-n\xff".as_slice(), b"--output=\xff", b"-ox=\xfe", b"-OuT:\xff", b"--rpath=x\xfe", b"/DeFaUlTlIb:\xff"]
    {
        let value = OsString::from_vec(word.to_vec());
        let words = transport(vec!["-o".into(), value.clone(), "--".into(), value]).unwrap();
        let ControlFlow::Continue(args) =
            bald_test_support_par::par(|par| bald_args::parse(par, words.iter().map(String::as_str))).unwrap()
        else {
            panic!()
        };
        assert_eq!(args.common.output.as_os_str().as_bytes(), word);
        assert!(matches!(&args.common.inputs[..], [input] if
            matches!(&input.kind, InputKind::NativeFile(path) if path.as_os_str().as_bytes() == word)));
    }
}

#[test]
fn consumed_separator_does_not_hide_an_unknown_native_option() {
    let words = transport(vec!["-o".into(), "--".into(), OsString::from_vec(b"-n\xff".to_vec())]).unwrap();
    assert!(bald_test_support_par::par(|par| bald_args::parse(par, words.iter().map(String::as_str))).is_err());
}

#[test]
fn leading_equals_on_short_output_uses_the_selected_elf_grammar() {
    use std::ffi::OsStr;
    let diagnostics = bald_args_diagnostics::Diagnostics::default();
    for name in [b"=image".as_slice(), b"=image\xff"] {
        let word = OsString::from_vec([b"-o".as_slice(), name].concat());
        let words = transport(vec![word, "entry.o".into()]).unwrap();
        let args = || words.iter().map(String::as_str);
        let result = bald_test_support_par::par(|par| {
            bald_args::parse_with_diagnostics_and_program(par, &diagnostics, args(), Some(OsStr::new("ld.lld")))
        });
        let ControlFlow::Continue(elf) = result.unwrap() else { panic!() };
        assert_eq!(elf.common.output.as_os_str().as_bytes(), name);
        let error = bald_test_support_par::par(|par| bald_args::parse(par, args()))
            .err()
            .expect("GNU abbreviation is ambiguous");
        assert!(error.to_string().contains("ambiguous"));
    }
}
