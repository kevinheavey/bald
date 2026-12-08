use bald_wasm_args::parse;
use bald_wasm_binary::build_id::BuildId;

#[test]
fn build_id_uses_the_last_actual_switch() {
    let forms: &[(&[&str], &str)] = &[
        (&["--build-id"], "fast"),
        (&["-build-id=tree"], "sha1"),
        (&["--build-id=uuid"], "uuid"),
        (&["--build-id=none"], "none"),
        (&["--build-id=0xabc"], "hex"),
        (&["--build-id="], "unknown --build-id style: "),
        (&["--build-id=0x0z"], "not a hexadecimal value: 0z"),
        (&["--export", "--build-id=bad"], "unchanged"),
        (&["extra.o"], "unchanged"),
    ];
    for &(first, a) in forms {
        for &(second, b) in forms {
            for &(third, c) in forms {
                let mut args = vec!["-o", "out", "in.o"];
                for words in [first, second, third] {
                    args.extend_from_slice(words);
                }
                let expected = [c, b, a].into_iter().find(|s| *s != "unchanged").unwrap_or("none");
                let result = parse(&args, false);
                if expected.contains(':') {
                    assert_eq!(result.err().unwrap().to_string(), expected, "{args:?}");
                    continue;
                }
                let options = result.unwrap().unwrap().0;
                assert!(
                    match options.build_id {
                        None => expected == "none",
                        Some(BuildId::Fast) => expected == "fast",
                        Some(BuildId::Sha1) => expected == "sha1",
                        Some(BuildId::Uuid) => expected == "uuid",
                        Some(BuildId::Hex(bytes)) => expected == "hex" && bytes == [0xab, 0x0c],
                    },
                    "{args:?}"
                );
            }
        }
    }
}

#[test]
fn winning_build_id_reports_in_configuration_order() {
    let mut args = vec!["--version", "--build-id=bad", "--export-table", "--shared", "--threads=0", "--max-memory=x"];
    let messages = [
        "--max-memory=x: number expected, but got 'x'",
        "--threads: expected a positive integer, but got '0'",
        "unknown --build-id style: bad",
        "-shared/-pie is incompatible with --export-table",
    ];
    assert_eq!(parse(&args, false).err().unwrap().to_string(), messages.join("\n"));
    args.push("--error-limit=2");
    assert_eq!(
        parse(&args, false).err().unwrap().to_string(),
        [messages[0], messages[1], "too many errors emitted, stopping now (use -error-limit=0 to see all errors)"]
            .join("\n")
    );
    args.push("--help");
    assert!(parse(&args, false).unwrap().is_none());
}
