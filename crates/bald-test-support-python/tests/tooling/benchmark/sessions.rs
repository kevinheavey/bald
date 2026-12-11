use std::fs;

use serde_json::{Value, json};

use super::super::{executable, python, successful, workspace};
use super::evaluate;

const PROBE: &str = r#"#!/bin/sh
set -eu
printf '%s\0' "${BALD_CACHE-unset}" "$@" >> "$PROBE"
printf '\0' >> "$PROBE"
while [ "$1" != -o ]; do shift; done
printf '#!/bin/sh\nexit 0\n' > "$2"
chmod +x "$2"
"#;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn replace_session_wrapper_matches_arguments_and_smoke_outputs() {
    for (order, caches) in [(0, ["unset", "0"]), (1, ["0", "unset"])] {
        let temporary = tempfile::tempdir().unwrap();
        let root = temporary.path();
        let linker = root.join("frozen-linker");
        executable(&linker, PROBE);
        let wrapper = root.join("ld");
        std::os::unix::fs::symlink(workspace().join("scripts/replace-ld.py"), &wrapper).unwrap();
        let output = root.join("out");
        let cold = output.with_extension("hist-cold");
        let log = root.join("rows");
        let calls = root.join("calls");
        let flags = ["--incremental", "--no-fork", "--threads=4"];
        successful(
            python()
                .arg(&wrapper)
                .args(["input.o", "-o"])
                .arg(&output)
                .env("HIST_BALD", &linker)
                .env("HIST_LOG", &log)
                .env("HIST_EXTRA", flags.join(" "))
                .env("HIST_ORDER", order.to_string())
                .env("HIST_SMOKE", r#"[{"argv": ["OUT"]}]"#)
                .env("PROBE", &calls)
                .env_remove("HIST_CAPTURE")
                .env_remove("HIST_MATCH"),
        );
        let calls = fs::read_to_string(calls).unwrap();
        let recorded: Vec<_> = calls.strip_suffix("\0\0").unwrap().split("\0\0").collect();
        assert_eq!(recorded.len(), 2);
        for (record, expected_cache) in recorded.into_iter().zip(caches) {
            let args: Vec<_> = record.split('\0').collect();
            let expected_path = if expected_cache == "0" { &cold } else { &output };
            assert_eq!(
                args,
                [
                    expected_cache,
                    "input.o",
                    "-o",
                    expected_path.to_str().unwrap(),
                    flags[0],
                    flags[1],
                    flags[2],
                    "--stats"
                ]
            );
        }
        let row: Value = serde_json::from_slice(&fs::read(log).unwrap()).unwrap();
        assert_eq!(row["cold_ok"], true);
        assert_eq!(row["smoke_same"], true);
        assert_eq!(row["smoke_crashed"], false);
        assert_eq!(row["extra"], json!(flags));
        assert!(!cold.exists());
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn generic_session_edit_uses_its_own_seed() {
    let result = evaluate(
        r#"import random
sessions = load_script("bench-replace-sessions.py")
first = sessions.rust_edit("generic", 1, 12, "    ", random.Random(3))
random.seed(900)
result = [first, sessions.rust_edit("generic", 1, 12, "    ", random.Random(3))]"#,
        Value::Null,
    );
    assert_eq!(result[0], result[1]);
    assert!(!result[0].is_null());
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn session_summary_rejects_invalid_outputs_including_the_baseline() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let rows = [
        json!({"cold_ok": false}),
        json!({"cold_ok": true, "smoke_same": false}),
        json!({"cold_ok": true, "smoke_crashed": true}),
    ];
    let logs: Vec<_> = rows
        .into_iter()
        .enumerate()
        .map(|(i, row)| {
            let path = root.join(format!("rows-{i}"));
            fs::write(&path, format!("{row}\n")).unwrap();
            path
        })
        .collect();
    let errors = evaluate(
        r#"summarize = load_script("bench-replace-sessions.py").summarize
def check(path):
    try:
        summarize(path)
    except RuntimeError as e:
        return str(e)
result = [check(path) for path in data]"#,
        json!(logs),
    );
    let errors: [String; 3] = serde_json::from_value(errors).unwrap();
    assert!(errors.iter().all(|error| error.contains("invalid outputs")), "{errors:?}");
}
