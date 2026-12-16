#![cfg(unix)]
use bald_native_argv::{HEADER, Parse, escape_response, transport};
use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
fn raw(bytes: &[u8]) -> OsString {
    OsString::from_vec(bytes.to_vec())
}

#[test]
fn native_inputs_and_literal_decoys_survive_utf8_handoffs() {
    let decoy = "--bald-internal-native-file=ff";
    let args =
        transport(vec!["-o".into(), "out".into(), raw(b"raw\xff.o"), "--".into(), decoy.into(), raw(b"-raw\xc3.o")]);
    // A loader's existing NUL-delimited UTF-8 snapshot preserves the canonical
    // typed stream; no raw path is mistaken for a string-only filename.
    let snapshot = args.join("\0");
    let mut argv: Vec<_> = snapshot.split('\0').collect();
    let mut parse = Parse::prepare(&mut argv);
    assert_eq!(parse.file(argv[2]).unwrap().unwrap().as_os_str().as_bytes(), b"raw\xff.o");
    assert_eq!(argv[4], decoy);
    assert!(parse.file(argv[4]).unwrap().is_none());
    assert_eq!(parse.file(argv[5]).unwrap().unwrap().as_os_str().as_bytes(), b"-raw\xc3.o");
    parse.finish().unwrap();
    assert!(std::str::from_utf8(OsStr::from_bytes(b"raw\xff.o").as_bytes()).is_err());
}

#[test]
fn flavor_prefixes_stay_ahead_of_the_native_transport_header() {
    for flavor in ["--flavor", "-flavor"] {
        let args = transport(vec![flavor.into(), "ld.bfd".into(), raw(b"raw\xff.o")]);
        assert_eq!(args, [flavor, "ld.bfd", HEADER, "--bald-internal-native-file=726177ff2e6f"]);
    }
}

#[test]
fn option_operands_cannot_silently_become_surrogate_paths() {
    let args = transport(vec!["-e".into(), raw(b"raw\xff"), "entry.o".into()]);
    let mut argv: Vec<_> = args.iter().map(String::as_str).collect();
    let parse = Parse::prepare(&mut argv);
    assert!(parse.finish().is_err());
    for word in [b"--bad\xff".as_slice(), b"@raw\xff.rsp"] {
        let args = transport(vec![raw(word)]);
        let mut argv: Vec<_> = args.iter().map(String::as_str).collect();
        let mut parse = Parse::prepare(&mut argv);
        assert!(parse.finish().is_err());
        let name = parse.unclaimed_option(argv[0]).unwrap().unwrap();
        assert_eq!(bald_input_file_name::decode(&name).as_ref(), word);
        parse.finish().unwrap();
    }
    let args = transport(vec!["--".into(), raw(b"--bad\xff")]);
    let mut argv: Vec<_> = args.iter().map(String::as_str).collect();
    let mut parse = Parse::prepare(&mut argv);
    assert_eq!(argv[0], "--");
    assert_eq!(parse.file(argv[1]).unwrap().unwrap().as_os_str().as_bytes(), b"--bad\xff");
    parse.finish().unwrap();
}

#[test]
fn primary_output_operands_keep_native_bytes() {
    let path = b"out\xff";
    let decoy = "--output=--bald-internal-native-file=ff";
    let args = transport(vec![
        "-o".into(),
        raw(path),
        raw(b"--output=out\xff"),
        raw(b"/OUT:out\xff"),
        raw(b"-Out:out\xff"),
        decoy.into(),
    ]);
    let snapshot = args.join("\0");
    let escaped = escape_response(decoy).unwrap();
    let mut argv: Vec<_> = snapshot.split('\0').chain([escaped.as_str()]).collect();
    let mut parse = Parse::prepare(&mut argv);
    for (arg, prefix) in argv[1..5].iter().zip(["", "--output=", "/OUT:", "-Out:"]) {
        let value = arg.strip_prefix(prefix).unwrap();
        assert_eq!(parse.output(value).unwrap().as_os_str().as_bytes(), path);
    }
    for arg in &argv[5..] {
        assert_eq!(*arg, decoy);
        let value = arg.strip_prefix("--output=").unwrap();
        assert_eq!(parse.output(value).unwrap().as_os_str(), value);
    }
    parse.finish().unwrap();
}

#[test]
fn response_lookalikes_restore_original_text_without_native_capability() {
    let decoy = "--bald-internal-native-file=ff";
    let escaped = escape_response(decoy).unwrap();
    let mut argv = vec![HEADER, "-o", &escaped, "--", &escaped];
    let mut parse = Parse::prepare(&mut argv);
    assert_eq!(argv, ["-o", decoy, "--", decoy]);
    assert!(parse.file(argv[1]).unwrap().is_none());
    assert!(parse.file(argv[3]).unwrap().is_none());
    parse.finish().unwrap();
    let mut plain = vec!["--", decoy];
    let mut parse = Parse::prepare(&mut plain);
    assert!(parse.file(decoy).unwrap().is_none());
}

#[test]
fn malformed_transport_rejects_nul_and_invalid_hex() {
    for text in ["--bald-internal-native-file=f", "--bald-internal-native-file=gg", "--bald-internal-native-file=00"] {
        let mut argv = vec![HEADER, text];
        let mut parse = Parse::prepare(&mut argv);
        assert!(parse.file(text).is_err());
    }
}

#[test]
fn native_path_options_keep_handoff_bytes_free_of_nuls() {
    use bald_native_argv::PathOption;
    let args = transport(vec![
        "-rpath".into(),
        raw(b"lib\xff"),
        raw(b"--rpath-link=other\xc3"),
        raw(b"/DEFAULTLIB:x\xff.lib"),
    ]);
    assert!(args.iter().all(|arg| !arg.contains('\0')));
    let snapshot = args.join("\0");
    let mut argv: Vec<_> = snapshot.split('\0').collect();
    let mut parse = Parse::prepare(&mut argv);
    assert_eq!(argv[0], "-rpath");
    let path = parse.separate_path_value(argv[1]).unwrap().unwrap();
    assert_eq!(bald_input_file_name::decode(&path).as_ref(), b"lib\xff");
    for (at, expected) in [b"other\xc3".as_slice(), b"x\xff.lib"].into_iter().enumerate() {
        let (kind, value) = parse.path_option(argv[at + 2]).unwrap().unwrap();
        assert!(matches!((at, kind), (0, PathOption::RpathLink) | (1, PathOption::DefaultLibrary)));
        assert_eq!(bald_input_file_name::decode(&value).as_ref(), expected);
    }
    parse.finish().unwrap();
}

#[test]
fn path_options_after_double_dash_are_inputs() {
    let args = transport(vec!["--".into(), "-rpath".into(), raw(b"lib\xff")]);
    let mut argv: Vec<_> = args.iter().map(String::as_str).collect();
    let mut parse = Parse::prepare(&mut argv);
    assert_eq!(argv[..2], ["--", "-rpath"]);
    assert_eq!(parse.file(argv[2]).unwrap().unwrap().as_os_str().as_bytes(), b"lib\xff");
    parse.finish().unwrap();
}

#[test]
fn quoted_option_markers_cannot_claim_native_bytes_from_another_word() {
    for decoy in ["--bald-internal-native-option=2dff", "--rpath=--bald-internal-native-file=ff"] {
        let words = transport(vec![decoy.into(), raw(b"-\xff")]);
        let mut argv: Vec<_> = words.iter().map(String::as_str).collect();
        let mut parse = Parse::prepare(&mut argv);
        assert_eq!(argv[0], decoy);
        assert!(parse.unclaimed_option(argv[0]).unwrap().is_none());
        assert!(parse.path_option(argv[0]).unwrap().is_none());
        assert_eq!(parse.output(argv[0]).unwrap().as_os_str(), decoy);
        assert!(parse.finish().is_err());
        assert_eq!(parse.output(argv[1]).unwrap().as_os_str().as_bytes(), b"-\xff");
        parse.finish().unwrap();
    }
}

#[test]
fn short_output_exposes_the_option_prefix_and_preserves_every_filename_byte() {
    for name in [b"\xff".as_slice(), b"x\xfe", b"=x\xff", b"ut:test\xff", b"meta--bald-internal-native-file=00\xfe"] {
        let raw_word = [b"-o".as_slice(), name].concat();
        let words = transport(vec![raw(&raw_word)]);
        let mut argv: Vec<_> = words.iter().map(String::as_str).collect();
        let mut native = Parse::prepare(&mut argv);
        let suffix = argv[0].strip_prefix("-o").unwrap();
        assert_eq!(native.output(suffix).unwrap().as_os_str().as_bytes(), name);
        native.finish().unwrap();
        let mut argv: Vec<_> = words.iter().map(String::as_str).collect();
        let mut native = Parse::prepare(&mut argv);
        assert_eq!(native.output(argv[0]).unwrap().as_os_str().as_bytes(), raw_word);
        native.finish().unwrap();
    }
}
