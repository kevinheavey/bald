use bald_driver_options::scan::{is_wasm_invocation, response_options};
use std::ffi::OsStr;

#[test]
fn a_split_wasm_selector_needs_a_visible_head_and_an_owned_value() {
    let program = Some(OsStr::new("bald"));
    for (flag, value) in [("-m", "wasm32"), ("-m", "wasm64"), ("--flavor", "wasm"), ("-flavor", "wasm")] {
        for (args, expected) in [
            (&[flag, value][..], true),
            (&[flag], false),
            (&[flag, "--", value], false),
            (&["--", flag, value], false),
            (&["-o", "--", flag, value], true),
            (&["--features", flag, value], false),
            (&["--features", flag, value, flag, value], true),
        ] {
            assert_eq!(is_wasm_invocation(args, program), expected, "{args:?}");
        }
        assert!(!is_wasm_invocation(&[flag, value], Some(OsStr::new("ld.bfd"))));
    }
}

#[test]
fn a_wasm_selector_changes_which_quoting_controls_are_visible() {
    let program = Some(OsStr::new("bald"));
    let options = ["--rsp-quoting", "posix", "--features", "--rsp-quoting=windows"];
    for (prefix, expected) in [
        (&["-mwasm64"][..], false),
        (&["--features", "-mwasm64"], true),
        (&["--features", "-mwasm64", "-m", "wasm32"], false),
    ] {
        let args = [prefix, &options].concat();
        let mode = response_options(args.iter().copied(), program, Default::default());
        assert_eq!(mode.windows_quoting, Some(expected), "{args:?}");
    }
}
