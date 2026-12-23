#![cfg(target_os = "linux")]

use std::ffi::OsStr;
use std::fs;
use std::io::{self, BufRead, BufReader, Seek, Write};
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::Command;

const GROUPS: &[&[&str]] = &[
    &["-p", "bald-pe-relink-artifact", "--lib", "--", "--nocapture"],
    &["-p", "bald-test-support-base", "--test", "tool_selection", "--", "--nocapture"],
    &["-p", "bald-test-support-elf", "--test", "readelf_formats", "--", "--nocapture"],
    &[
        "-p",
        "bald-macho",
        "--test",
        "linking_regressions",
        "--",
        "arm64e_final_images_advertise_the_versioned_userland_abi",
        "--exact",
        "--nocapture",
    ],
    &[
        "-p",
        "bald",
        "--test",
        "macho_lto_features",
        "--",
        "apple_bitcode_reports_missing_compatible_backend_without_aborting",
        "--exact",
        "--nocapture",
    ],
    &[
        "-p",
        "bald",
        "--test",
        "macho_fast_relink",
        "--",
        "repeated_edits_reuse_symbol_names_and_keep_the_signature_in_place",
        "--exact",
        "--nocapture",
    ],
    &["-p", "bald", "--test", "pe_options_debug", "--", "pdb_and_codeview_identity_match", "--exact", "--nocapture"],
];

fn has_skip(line: &str) -> bool {
    line.match_indices(':').any(|(i, _)| {
        let word = line[..i].rsplit(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap_or("");
        word.eq_ignore_ascii_case("skip") || word.eq_ignore_ascii_case("skipping")
    })
}

fn check(cargo: &OsStr, workspace: &Path, tmp: &Path, arguments: &[&str], log: &mut impl Write) -> Result<(), String> {
    let mut output = tempfile::tempfile().unwrap();
    let mut command = Command::new(cargo);
    let status = command
        .current_dir(workspace)
        .envs([("TMPDIR", tmp), ("TMP", tmp), ("TEMP", tmp)])
        .args(["test", "--profile", "ci-test", "--locked"])
        .args(arguments)
        .stdout(output.try_clone().unwrap())
        .stderr(output.try_clone().unwrap())
        .status()
        .map_err(|err| format!("Unable to run {command:?}: {err}"))?;
    output.rewind().unwrap();
    let mut passed = false;
    let mut skipped = false;
    for line in BufReader::new(output).split(b'\n') {
        let line = line.unwrap();
        writeln!(log, "{}", String::from_utf8_lossy(&line)).unwrap();
        let line = String::from_utf8_lossy(&line);
        passed |= line
            .strip_prefix("test result: ok. ")
            .and_then(|rest| rest.split_once(" passed;"))
            .and_then(|(count, _)| count.parse::<usize>().ok())
            .is_some_and(|count| count > 0);
        skipped |= has_skip(&line);
    }
    log.flush().unwrap();
    if !status.success() || !passed || skipped {
        return Err(format!("Required portability test failed or skipped: {command:?} ({status})"));
    }
    Ok(())
}

fn portability(cargo: &OsStr, workspace: &Path, log: &mut impl Write) -> Result<(), String> {
    let temporary = tempfile::Builder::new().prefix("bald-portability-").tempdir().unwrap();
    let physical = temporary.path().join("physical temp");
    fs::create_dir(&physical).unwrap();
    let alias = temporary.path().join("symlink temp");
    symlink(physical.canonicalize().unwrap(), &alias).unwrap();
    // Run sequentially so a concurrent Cargo relink cannot invalidate the executable identity.
    for group in GROUPS {
        check(cargo, workspace, &alias, group, log)?;
    }
    Ok(())
}

#[test]
#[ignore = "builds and runs the required cross-format portability suites"]
fn required_linux_portability_regressions() {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    portability(OsStr::new("cargo"), &workspace, &mut io::stdout().lock()).unwrap_or_else(|error| panic!("{error}"));
    println!("Linux portability regressions passed (no skipped cases).");
}

fn fake_cargo(path: &Path, text: &str) {
    fs::write(path, text).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[test]
fn gate_rejects_skips_empty_runs_and_failures() {
    let temp = tempfile::tempdir().unwrap();
    let cargo = temp.path().join("cargo");
    for (text, status, pass) in [
        ("test result: ok. 1 passed; 0 failed;", 0, true),
        // not a skip: the gate must reject this output, whatever its case.
        ("SKIPPING: tool unavailable\ntest result: ok. 1 passed; 0 failed;", 0, false),
        ("linker_skip: unrelated\ntest result: ok. 1 passed; 0 failed;", 0, true),
        ("test result: ok. 0 passed; 0 failed;", 0, false),
        ("test result: ok. 1 passed; 0 failed;", 101, false),
    ] {
        fake_cargo(&cargo, &format!("#!/bin/sh\nprintf '%s\\n' '{text}' >&2\nexit {status}\n"));
        assert_eq!(
            check(cargo.as_os_str(), temp.path(), temp.path(), &["-p", "fixture"], &mut io::sink()).is_ok(),
            pass,
            "{text}"
        );
    }
}

#[test]
fn gate_runs_all_groups_in_order_with_a_symlink_temp_directory() {
    let temp = tempfile::tempdir().unwrap();
    let cargo = temp.path().join("cargo");
    fake_cargo(
        &cargo,
        r#"#!/bin/sh
case "$TMPDIR" in *" "*) ;; *) exit 2 ;; esac
test -h "$TMPDIR" && test -d "$TMPDIR" && test "$TMPDIR" = "$TMP" && test "$TMPDIR" = "$TEMP" || exit 3
printf '%s\n' "$*" >> cargo-calls
printf '%s\n' 'test result: ok. 1 passed;'
"#,
    );
    portability(cargo.as_os_str(), temp.path(), &mut io::sink()).unwrap();
    let expected: Vec<_> =
        GROUPS.iter().map(|group| format!("test --profile ci-test --locked {}", group.join(" "))).collect();
    let actual = fs::read_to_string(temp.path().join("cargo-calls")).unwrap();
    assert_eq!(actual.lines().collect::<Vec<_>>(), expected);
}
