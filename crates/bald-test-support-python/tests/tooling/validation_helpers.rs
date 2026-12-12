use std::fs;

use serde_json::{Value, json};

use super::evaluate;

#[test]
#[ignore = "requires managed Python"]
fn diagnostic_deduplication_preserves_the_first_fixture() {
    let temp = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"
import fuzz_support as support
seen = {}
first, second = [value.encode() for value in data["messages"]]
result = {
    "first": support.record_crash(seen, "PANIC", first, data=b"fixture original", directory=data["root"]),
    "duplicate": support.record_crash(seen, "PANIC", second, data=b"fixture edited", directory=data["root"]),
    "long_key": support.record_crash(seen, "PANIC", second, data=b"fixture edited", key_bytes=90),
    "ignored": support.record_crash(seen, None, b"ignored"),
    "count": len(seen),
}
"#,
        json!({"root": temp.path(), "messages": [format!("{}first", "x".repeat(80)), format!("{}second", "x".repeat(80))]}),
    );
    let key = result["first"].as_str().expect("first diagnostic key");
    assert!(key.bytes().all(|byte| byte.is_ascii_hexdigit()));
    assert_eq!(fs::read(temp.path().join(format!("PANIC_{key}.bin"))).unwrap(), b"fixture original");
    assert_eq!(result["duplicate"], Value::Null);
    assert!(result["long_key"].is_string());
    assert_ne!(result["long_key"], result["first"]);
    assert_eq!(result["ignored"], Value::Null);
    assert_eq!(result["count"], 2);
}

#[test]
#[ignore = "requires managed Python"]
fn mocked_process_outcomes_keep_diagnostics_and_remove_temporary_files() {
    let temp = tempfile::tempdir().unwrap();
    let cases = [
        (0, "", true, None),
        (1, "bad input", true, None),
        (-11, "fault", false, Some("SIGNAL11")),
        (101, "", false, Some("PANIC")),
        (1, "thread panicked", false, Some("PANIC")),
        (139, "", true, Some("SIGNAL11")),
        (139, "", false, None),
    ];
    for index in 0..=cases.len() {
        fs::write(temp.path().join(format!("{index}.o")), b"").unwrap();
    }
    let specs: Vec<_> = cases.iter().map(|&(code, text, encoded, _)| (code, text, encoded)).collect();
    let result = evaluate(
        r#"
from pathlib import Path
import subprocess
from unittest.mock import patch
import fuzz_support as support
root = Path(data["root"])
result = []
for index, (code, text, encoded) in enumerate(data["cases"]):
    output = subprocess.CompletedProcess([], code, b"", text.encode())
    with patch.object(support.subprocess, "run", return_value=output):
        verdict, stderr = support.run_crash_command(["fixture"], cleanup=[root / f"{index}.o"],
                                                    encoded_signals=encoded)
    result.append([verdict, stderr.decode()])
with patch.object(support.subprocess, "run", side_effect=subprocess.TimeoutExpired("fixture", 10)):
    verdict, stderr = support.run_crash_command(["fixture"], cleanup=[root / f'{len(data["cases"])}.o'])
result.append([verdict, stderr.decode()])
"#,
        json!({"root": temp.path(), "cases": specs}),
    );
    assert_eq!(result.as_array().unwrap().len(), cases.len() + 1);
    for (index, &(_, stderr, _, expected)) in cases.iter().enumerate() {
        assert_eq!(result[index], json!([expected, stderr]), "process case {index}");
    }
    assert_eq!(result[cases.len()], json!(["HANG", ""]));
    assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 0);
}

#[test]
#[ignore = "requires managed Python"]
fn cleanup_and_receipts_keep_success_output_failures_and_harness_errors_distinct() {
    let temp = tempfile::tempdir().unwrap();
    for name in ["ok", "finding", "harness", "receipt-finding", "receipt-harness"] {
        let root = temp.path().join(name);
        fs::create_dir_all(root.join("case")).unwrap();
        fs::create_dir(root.join("failures")).unwrap();
        fs::write(root.join("case/input.o"), b"fixture bytes").unwrap();
    }
    let report = evaluate(
        r#"
import contextlib, io
from pathlib import Path
import fuzz_support as support
root = Path(data)
execute = support.make_case_runner(ValueError, KeyError)
cases = [("ok", None), ("finding", ValueError("fixture failed")), ("harness", KeyError("fixture tool"))]
routes = []
for name, error in cases:
    case_root = root / name
    def operation():
        if error is not None:
            raise error
    with contextlib.redirect_stderr(io.StringIO()):
        routes.append(execute(case_root / "case", case_root / "failures", 42, 0, operation))
receipts = []
for name, is_harness in [("receipt-finding", False), ("receipt-harness", True)]:
    case_root = root / name
    diagnostics = io.StringIO()
    with contextlib.redirect_stderr(diagnostics):
        result = support.preserve_failure(case_root / "case", case_root / "failures", 123, 7,
                                          ValueError("fixture failed"), kind="wrap", harness=is_harness)
    receipts.append([result, diagnostics.getvalue()])
result = {"routes": routes, "receipts": receipts}
"#,
        json!(temp.path()),
    );
    assert_eq!(report["routes"], json!([0, 1, 2]));
    for (name, present) in [("ok", true), ("finding", false), ("harness", false)] {
        assert_eq!(temp.path().join(name).join("case").exists(), present, "{name}");
    }
    for (index, name, prefix, code) in
        [(0, "receipt-finding", "wrap-123-", 1), (1, "receipt-harness", "harness-wrap-123", 2)]
    {
        let paths: Vec<_> =
            fs::read_dir(temp.path().join(name).join("failures")).unwrap().map(|entry| entry.unwrap().path()).collect();
        assert_eq!(paths.len(), 1, "{name}");
        assert!(paths[0].file_name().unwrap().to_str().unwrap().starts_with(prefix), "{paths:?}");
        assert_eq!(fs::read(paths[0].join("input.o")).unwrap(), b"fixture bytes");
        assert_eq!(report["receipts"][index][0], code);
        assert!(report["receipts"][index][1].as_str().unwrap().contains("seed 123: fixture failed"));
    }
}

#[test]
#[ignore = "requires managed Python"]
fn windows_preparation_keeps_tool_pins_and_reuses_the_interpreter() {
    let temp = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"
from pathlib import Path
from unittest.mock import patch
prepare = load_script("prepare-windows-apps.py")
root = Path(data)
with patch.object(prepare, "run") as run:
    python = prepare.cmake_python(root, "llvm")
    first = [run.call_count, list(map(str, run.call_args.args[0]))]
python.parent.mkdir(parents=True, exist_ok=True)
python.touch()
with patch.object(prepare, "run") as run:
    reused = prepare.cmake_python(root, "blender")
    second = [run.call_count, str(reused)]
result = [first, second, str(python)]
"#,
        json!(temp.path()),
    );
    assert_eq!(result[0][0], 2);
    for pin in ["cmake==3.31.6", "ninja==1.11.1.4"] {
        assert!(result[0][1].as_array().unwrap().iter().any(|arg| arg == pin), "missing {pin}");
    }
    assert_eq!(result[1][0], 1);
    assert_eq!(result[1][1], result[2]);
}

#[test]
#[ignore = "requires managed Python"]
fn probe_comparison_detects_missing_words_and_abnormal_exits() {
    let result = evaluate(
        r#"
from subprocess import CompletedProcess
from fuzz_probes import compare, failure
def failed(code, message=""):
    return failure(CompletedProcess([], code, stderr=message))
short, long = {0: ["g0"]}, {0: ["g0", "g1"]}
result = [bool(compare(a, b, [0], lambda *_: True)) for a, b in
          [(short, long), (long, short), (long, long), (failed(1), failed(1, "other"))]]
for code, message in [(101, ""), (-11, ""), (139, ""), (1, "panicked"), (124, "")]:
    bad = failed(code, message)
    result.extend(bool(compare(a, b, [0])) for a, b in [(bad, failed(1)), (failed(1), bad), (bad, bad)])
"#,
        json!({}),
    );
    assert_eq!(&result.as_array().unwrap()[..4], &[json!(true), json!(true), json!(false), json!(false)]);
    assert!(result.as_array().unwrap()[4..].iter().all(|entry| entry == true));
}

#[test]
#[ignore = "requires managed Python"]
fn mutation_cleanup_keeps_distinct_timeouts_and_replayable_commands() {
    let temp = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"
from pathlib import Path
import contextlib, io, subprocess, sys
from unittest.mock import patch
import fuzz_support as support
root = Path(data["root"])
clean = root / "clean"
clean.mkdir()
seen = {}
command = [sys.executable, "-c", "import sys; print(open(sys.argv[1], 'rb').read().hex(), sys.argv[2])",
           "@IN@", "one"]
with contextlib.redirect_stdout(io.StringIO()):
    assert support.finish_mutations(1, {}, clean) == 0 and not clean.exists()
    with patch.object(support, "run_crash_command", return_value=("HANG", b"")):
        for content, mode in [(b"a", "one"), (b"a", "one"), (b"a", "two"), (b"b", "one")]:
            command[-1] = mode
            support.run_mutation(str(root), seen, command, content, suffix=".a")
    assert support.finish_mutations(4, seen, root) == 1
result = sorted(subprocess.check_output([sys.executable, script], text=True).strip()
                for script in (root / "crashes").glob("*.py"))
"#,
        json!({"root": temp.path()}),
    );
    assert_eq!(result, json!(["61 one", "61 two", "62 one"]));
}

#[test]
#[ignore = "requires managed Python"]
fn semantic_rounds_cover_all_pairs_and_preserve_cross_assembler_flags() {
    let result = evaluate(
        r#"
from itertools import islice, product
from unittest.mock import patch
from fuzz_targets import MODES, TARGETS, Target, target_schedule
targets = list(TARGETS.values())
expected = set(product(targets, MODES))
def rounds():
    stream = target_schedule(42, targets + targets[:1], MODES)
    return [list(islice(stream, len(expected))) for _ in range(4)]
schedule = rounds()
assert schedule == rounds()
assert all(set(items) == expected for items in schedule)
assert schedule[0] != schedule[1]
with patch("sys.platform", "linux"), patch("shutil.which", return_value="/tools/as"):
    assert Target("x86_64", None).assembler == ("/tools/as", "--64")
    assert TARGETS["aarch64"].assembler == ("aarch64-linux-gnu-gcc", "-c")
with patch("shutil.which", return_value=None):
    assert Target("x86_64", None).assembler == ("gcc", "-c")
result = True
"#,
        json!({}),
    );
    assert_eq!(result, true);
}

#[test]
#[ignore = "requires managed Python"]
fn semantic_summary_counts_only_comparisons_and_distinct_states() {
    let temp = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"
import contextlib, io, json
from pathlib import Path
from unittest.mock import patch
import fuzz_targets as targets
root = Path(data["root"])
def action(case, bald, rng, target, mode):
    (case / "manifest.json").write_text(json.dumps({"coverage": {"bridge": True}}))
    return next(outcomes)
def cases(prefix, budget, seed, run, finding, harness):
    for _ in range(3):
        run(root, None)
    return 0, 3
outcomes = iter([None, "matched rejection", "skipped"])
output = io.StringIO()
with patch.object(targets, "run_cases", cases), contextlib.redirect_stdout(output), patch.object(
        targets, "add_target_arguments", return_value=([targets.TARGETS["x86_64"]], ["gnu"], [])):
    targets.run_target_cases("fixture", "", 0, 0, root, [], action, ValueError, KeyError, tools=())
result = output.getvalue()
"#,
        json!({"root": temp.path()}),
    );
    let text = result.as_str().unwrap();
    assert!(text.contains("2 compared, 1 accepted, 1 matched rejections, 1 skipped"));
    assert!(text.contains("1 distinct recorded coverage combinations"));
    assert!(text.contains("bridge 2"));
}
