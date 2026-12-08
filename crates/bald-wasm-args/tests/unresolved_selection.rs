use bald_wasm_args::parse;
use bald_wasm_unresolved::{Action, Policy};

#[test]
fn unresolved_options_match_rightmost_operand_and_severity() {
    let flags = [
        "-unresolved-symbols=report-all",
        "--unresolved-symbols=ignore-all",
        "--unresolved-symbols=import-dynamic",
        "--unresolved-symbols=",
        "--unresolved-symbols=bad",
        "-warn-unresolved-symbols",
        "--error-unresolved-symbols",
        "--allow-undefined",
        "-import-undefined",
    ];
    for first in flags {
        for second in flags {
            for third in flags {
                let sequence = [first, second, third];
                let args = ["-o", "out", "in.o", first, second, third];
                let got = parse(&args, false);
                let value = sequence.iter().rev().find_map(|arg| arg.split_once('=').map(|(_, value)| value));
                let action = match value {
                    Some(bad @ ("" | "bad")) => {
                        assert_eq!(
                            got.err().unwrap().to_string(),
                            format!("unknown --unresolved-symbols value: {bad}"),
                            "{sequence:?}"
                        );
                        continue;
                    }
                    _ if sequence.contains(&"--allow-undefined") => Action::Ignore,
                    Some("ignore-all") => Action::Ignore,
                    Some("import-dynamic") => Action::ImportDynamic,
                    _ => {
                        let severity = sequence.iter().rev().find(|arg| arg.ends_with("unresolved-symbols"));
                        if severity == Some(&"-warn-unresolved-symbols") { Action::Warn } else { Action::Error }
                    }
                };
                let import_undefined =
                    sequence.contains(&"--allow-undefined") || sequence.contains(&"-import-undefined");
                assert_eq!(got.unwrap().unwrap().0.unresolved, Policy { action, import_undefined }, "{sequence:?}");
            }
        }
    }
}

#[test]
fn separate_operand_is_consumed_and_help_precedes_policy_validation() {
    assert!(parse(&["--unresolved-symbols", "bad", "--help"], false).unwrap().is_none());
    let error = parse(&["--unresolved-symbols", "--help", "--version"], false).err().unwrap();
    assert_eq!(error.to_string(), "unknown --unresolved-symbols value: --help");
    assert!(
        parse(&["--unresolved-symbols", "", "--unresolved-symbols", "ignore-all", "--version"], false)
            .unwrap()
            .is_none()
    );
}
