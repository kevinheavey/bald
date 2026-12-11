use std::fs;
use std::path::Path;

use super::{python, successful};

fn check(run_with: &Path) {
    let output = successful(
        python()
            .args([
                "-c",
                "import bench_rwargs, json, sys; print(json.dumps(bench_rwargs.argv(sys.argv[1], ['ld'], '/out')))",
            ])
            .arg(run_with),
    );
    let actual: Vec<String> = serde_json::from_slice(&output.stdout).unwrap();
    let input = run_with.with_file_name("input.o");
    assert_eq!(actual, ["ld", "-z", "now", input.to_str().unwrap(), "-o", "/out"]);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn run_with_accepts_legacy_and_array_linker_commands() {
    let temporary = tempfile::tempdir().unwrap();
    let run_with = temporary.path().join("run-with");
    for marker in [r#"exec $LINKER_WRAPPER "$L""#, r#"exec "${L[@]}""#] {
        let script = r#"#!/usr/bin/env bash
D=$(dirname $BASH_SOURCE)
@EXEC@ \
  -z \
  now \
  -o $OUT \
  $D/input.o \
  "$@"
"#;
        fs::write(&run_with, script.replace("@EXEC@", marker)).unwrap();
        check(&run_with);
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn run_with_accepts_current_response_file_format() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let run_with = root.join("run-with");
    fs::write(root.join("at-0.txt"), "\"-z\"\n\"now\"\n\"-o\"\n\"$OUT\"\n\"$D/input.o\"\n").unwrap();
    fs::write(
        &run_with,
        r#"#!/usr/bin/env bash
D=$(dirname $BASH_SOURCE)
RSP_0=$(mktemp)
while IFS= read -r LINE || [ -n "$LINE" ]; do
LINE="${LINE//\\$D/$D}"
done < "$D/at-0.txt" > "$RSP_0"
exec "${L[@]}" \
  @$RSP_0 \
  '-o' \
  \'\'"$OUT"\'\'\
  "$@"
"#,
    )
    .unwrap();
    check(&run_with);
}
