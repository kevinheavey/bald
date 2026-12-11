use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use super::{evaluate, executable, run};

fn suite(code: &str, input: Value) -> Value {
    evaluate(
        &format!(
            r#"
from argparse import Namespace
from contextlib import redirect_stdout
from pathlib import Path
from upstream_testsuite import linker_shim, report, run
gold = load_script("difftest-gold-testsuite.py")
ld64 = load_script("difftest-ld64-testsuite.py")
with redirect_stdout(sys.stderr):
{code}
"#
        ),
        input,
    )
}

fn script(root: &Path, name: &str, body: &str) -> std::path::PathBuf {
    let path = root.join(name);
    executable(&path, &format!("#!/bin/sh\n{body}\n"));
    path
}

#[test]
#[ignore = "requires managed Python"]
fn shim_preserves_arguments_exit_status_and_failed_link_trace() {
    let temp = tempfile::Builder::new().prefix("suite checks ").tempdir().unwrap();
    let root = temp.path();
    let linker = script(root, "fake linker", r#"printf "%s\n" "$@"; exit 7"#);
    let trace = root.join("trace.jsonl");
    let shim =
        suite("    result = str(linker_shim(*map(Path, data)))", json!([root.join("shim space"), linker, trace]));
    let args = ["-r", "file with space.o", "$literal"];
    let output = run(Command::new(shim.as_str().unwrap()).args(args).current_dir(root));
    assert_eq!(output.status.code(), Some(7));
    assert_eq!(String::from_utf8(output.stdout).unwrap().lines().collect::<Vec<_>>(), args);
    let trace: Value = serde_json::from_slice(&fs::read(trace).unwrap()).unwrap();
    assert_eq!(trace["args"], json!(args));
}

#[test]
#[ignore = "requires managed Python"]
fn ld64_checks_all_markers_exit_status_and_actual_linking() {
    let result = suite(
        "    result = [ld64.verdict(*case) for case in data]",
        json!([
            ["PASS first\nFAIL later\n", 0, 1],
            ["PASS case\n", 2, 1],
            ["PASS case\n", 0, 0],
            ["building only\n", 0, 1],
            ["PASS case\n", 124, 1],
            ["PASS case\n", 0, 1],
        ]),
    );
    assert_eq!(result, json!(["FAIL", "FAIL", "UNTESTED", "UNTESTED", "TIMEOUT", "PASS"]));
}

#[test]
#[ignore = "requires managed Python and make"]
fn ld64_runs_fresh_makefiles_through_direct_and_compiler_links() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let source = root.join("source");
    let case = source.join("unit-tests/test-cases/routing");
    for directory in [&case, &source.join("unit-tests/include"), &source.join("unit-tests/bin")] {
        fs::create_dir_all(directory).unwrap();
    }
    fs::write(
        case.join("Makefile"),
        "all:\n\t@test ! -f stale\n\t@touch stale\n\t$(LD) input.o\n\t$(CC) input.o\n\t@echo \"PASS routing\"\n",
    )
    .unwrap();
    let driver = script(
        root,
        "fake-clang",
        "for arg do\ncase \"$arg\" in\n--ld-path=*) exec \"${arg#--ld-path=}\" compiler.o;;\nesac\ndone\nexit 9",
    );
    let reference = script(root, "reference-exe", "exit 0");
    let candidate = script(root, "candidate", "exit 1");
    let results = suite(
        r#"
    source, work, reference, candidate = map(Path, data[:4])
    tools = data[4]
    result = [
        ld64.check(source, work, side, linker, ["arm64"], [], tools, 5)["arm64/routing"]
        for side, linker in [("reference", reference), ("reference", reference), ("bald", candidate)]
    ]
"#,
        json!([source, root, reference, candidate, {
            "clang": driver, "clang++": driver, "as": driver, "otool": driver, "sdk": "sdk with spaces"
        }]),
    );
    for (result, status, links) in [(&results[0], "PASS", 2), (&results[1], "PASS", 2), (&results[2], "FAIL", 1)] {
        assert_eq!(result["status"], status);
        assert_eq!(result["links"], links);
    }
}

#[test]
#[ignore = "requires managed Python"]
fn gold_reads_literal_script_suffixes_and_flags_missing_results() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("script.sh.trs"), ":test-result: PASS\n").unwrap();
    fs::write(root.join("program.trs"), ":test-result: SKIP\n").unwrap();
    let results =
        suite("    result = gold.verdicts(Path(data[0]), data[1])", json!([root, ["script.sh", "program", "missing"]]));
    for (name, status) in [("script.sh", "PASS"), ("program", "SKIP"), ("missing", "MISSING")] {
        assert_eq!(results[name]["status"], status);
    }
}

#[test]
#[ignore = "requires managed Python and make"]
fn gold_runs_remaining_tests_after_fixture_failure_and_excludes_units() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let tree = root.join("build");
    let gold = tree.join("gold");
    fs::create_dir_all(&gold).unwrap();
    fs::write(gold.join("ld-new"), "placeholder").unwrap();
    let reference = script(root, "reference", "exit 0");
    script(
        &gold,
        "config.status",
        "mkdir -p testsuite/gcctestdir\nln -s ../../ld-new testsuite/gcctestdir/ld\n\
        cat > testsuite/Makefile <<'EOF'\nTESTS = broken.sh working.sh object_unittest\n\
        check:\n\t./gcctestdir/ld input.o\n\t@false\ncheck-TESTS:\n\
        \t@echo ':test-result: FAIL' > broken.sh.trs\n\t@echo ':test-result: PASS' > working.sh.trs\nEOF",
    );
    let alias = root.join("work alias");
    symlink(root, &alias).unwrap();
    let found = suite(
        "    result = gold.check(Path(data[0]), Path(data[1]), 'reference', Path(data[2]), 1, 5)",
        json!([tree, alias, reference]),
    );
    assert_eq!(found.as_object().unwrap().keys().map(String::as_str).collect::<Vec<_>>(), ["broken.sh", "working.sh"]);
    assert_eq!(found["working.sh"]["status"], "PASS");
    let status: Value = serde_json::from_slice(&fs::read(root.join("reference-status.json")).unwrap()).unwrap();
    assert_eq!(status["fixture_build"], 2);
}

#[test]
#[ignore = "requires managed Python"]
fn absent_candidate_and_reference_failures_cannot_pass_the_gate() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let results = suite(
        r#"
    work = Path(data[0])
    reference, candidate = data[1:]
    args = Namespace(update=False, expect=None, report_only=False)
    result = [report(work, reference, candidate, {}, args)]
    args.report_only = True
    result.append(report(work, reference, candidate, {}, args))
    try:
        report(work, {"none": {"status": "FAIL"}}, candidate, {}, args)
    except SystemExit:
        result.append("SystemExit")
"#,
        json!([root, {"good": {"status": "PASS"}, "environment": {"status": "FAIL"}}, {"environment": {"status": "PASS"}}]),
    );
    assert_eq!(results, json!([1, 0, "SystemExit"]));
    assert_eq!(fs::read_to_string(root.join("findings.tsv")).unwrap(), "good\tMISSING\n");
    assert_eq!(fs::read_to_string(root.join("bald-passes.txt")).unwrap(), "");
}

#[test]
#[ignore = "requires managed Python"]
fn gate_detects_reference_coverage_loss_and_only_updates_observed_passes() {
    let temp = tempfile::tempdir().unwrap();
    let expected = temp.path().join("gate.txt");
    let results = suite(
        r#"
    expected = Path(data[0])
    reference, current = data[1:]
    args = Namespace(update=True, expect=expected, report_only=False)
    result = [report(expected.parent, reference, reference, {}, args)]
    args.update = False
    result.append(report(expected.parent, current, reference, {}, args))
    args.update = True
    result.append(report(expected.parent, current, reference, {}, args))
"#,
        json!([expected, {"good": {"status": "PASS"}, "lost": {"status": "PASS"}},
            {"good": {"status": "PASS"}, "lost": {"status": "SKIP"}}]),
    );
    assert_eq!(results, json!([0, 1, 0]));
    assert_eq!(fs::read_to_string(expected).unwrap(), "good\n");
}

#[test]
#[ignore = "requires managed Python"]
fn timeout_fails_after_successful_output() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let hang = script(root, "hang", "echo PASS early\nexec sleep 30");
    let log = root.join("timeout.log");
    let result =
        suite("    result = run([Path(data[0])], Path(data[1]), Path(data[2]), timeout=0.1)", json!([hang, root, log]));
    assert_eq!(result, 124);
    assert!(fs::read_to_string(log).unwrap().contains("HARNESS TIMEOUT"));
}
