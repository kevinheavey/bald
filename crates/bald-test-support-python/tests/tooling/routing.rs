use std::fs;
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::process::Command;

use super::{python, successful, workspace};

#[test]
#[ignore = "requires the validation Python toolchain"]
fn replay_removes_compiler_routing_and_output_flags() {
    for (arguments, expected) in [
        (
            &["-B/sysroot/gcc-ld", "-fuse-ld=lld", "-Wl,-Bdynamic", "first.o", "-o", "old-output"][..],
            &["-Wl,-Bdynamic", "first.o"][..],
        ),
        (&["-B", "/sysroot/gcc-ld", "-fuse-ld", "lld", "-oold", "second.o"][..], &["second.o"][..]),
    ] {
        let output = successful(
            python()
                .args([
                    "-c",
                    r#"import json,sys
from script_support import load_script
print(json.dumps(load_script("route-replay-compiler.py").replay_arguments(sys.argv[1:])))"#,
                ])
                .args(arguments),
        );
        let actual: Vec<String> = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(actual, expected);
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn capture_selects_basenames_and_full_paths() {
    let output = successful(python().args([
        "-c",
        r#"import json, os
from script_support import load_script
matches = load_script("route-capture-compiler.py").should_preserve
patterns = os.pathsep.join(("pueue-*", "pueued-*"))
print(json.dumps([
    matches("/tmp/target/debug/deps/pueue-1234", patterns),
    matches("/tmp/target/debug/deps/pueued-5678", patterns),
    matches("/tmp/target/debug/deps/build_script_build-1234", patterns),
    matches("/tmp/special/target/debug/deps/anything", "/tmp/special/*"),
]))"#,
    ]));
    assert_eq!(serde_json::from_slice::<Vec<bool>>(&output.stdout).unwrap(), [true, true, false, true]);
}

#[test]
#[ignore = "requires the validation Python toolchain and host C tools"]
fn capture_materializes_thin_archive_members() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    fs::write(root.join("value.c"), "int captured_value(void) { return 7; }\n").unwrap();
    successful(Command::new("cc").current_dir(root).args(["-c", "value.c", "-o", "value.o"]));
    successful(Command::new("ar").current_dir(root).args(["crsT", "libvalue.a", "value.o"]));

    let output = successful(
        python().args([
            "-c",
            r#"import json, sys
from pathlib import Path
from script_support import load_script
root = Path(sys.argv[1])
args, directory = load_script("route-capture-compiler.py").preserve_inputs(root / "capture", "thin", [str(root / "libvalue.a")])
print(json.dumps([args, str(directory)]))"#,
        ]).arg(root),
    );
    let (arguments, directory): (Vec<PathBuf>, PathBuf) = serde_json::from_slice(&output.stdout).unwrap();
    let [preserved] = arguments.as_slice() else { panic!("{arguments:?}") };
    assert_eq!(preserved.parent(), Some(directory.as_path()));
    assert!(fs::read(preserved).unwrap().starts_with(b"!<arch>\n"));
    fs::remove_file(root.join("libvalue.a")).unwrap();
    fs::remove_file(root.join("value.o")).unwrap();
    fs::write(
        root.join("main.c"),
        "int captured_value(void);\nint main(void) { return captured_value() == 7 ? 0 : 1; }\n",
    )
    .unwrap();
    successful(Command::new("cc").current_dir(root).arg("main.c").arg(preserved).args(["-o", "check"]));
    successful(&mut Command::new(root.join("check")));
}

#[test]
#[ignore = "requires the validation Python toolchain and host C tools"]
fn capture_runs_and_records_the_multicall_compiler_alias() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    fs::write(
        root.join("argv0.c"),
        "#include <string.h>\nint main(int argc, char **argv) { return strstr(argv[0], \"++\") == 0; }\n",
    )
    .unwrap();
    successful(Command::new("cc").current_dir(root).args(["argv0.c", "-o", "multicall"]));
    let alias = root.join("compiler++");
    symlink(root.join("multicall"), &alias).unwrap();
    let records = root.join("records");
    successful(
        python()
            .arg(workspace().join("scripts/route-capture-compiler.py"))
            .env("BALD_CAPTURE_COMPILER", &alias)
            .env("BALD_CAPTURE_DIR", &records)
            .env_remove("BALD_CAPTURE_PRESERVE"),
    );
    let records: Vec<_> = fs::read_dir(records).unwrap().map(|entry| entry.unwrap().path()).collect();
    let [record] = records.as_slice() else { panic!("{records:?}") };
    assert!(record.file_name().unwrap().to_str().unwrap().starts_with("compiler-"));
    assert_eq!(record.extension().unwrap(), "json");
    let record: serde_json::Value = serde_json::from_slice(&fs::read(record).unwrap()).unwrap();
    assert_eq!(record["compiler"], alias.to_str().unwrap());
}
