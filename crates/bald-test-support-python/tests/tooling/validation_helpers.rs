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
    with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired(command, 10)):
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
fn mutation_runs_verify_the_outputs_of_successful_links() {
    let temp = tempfile::tempdir().unwrap();
    let result = evaluate(
        r#"
from pathlib import Path
import contextlib, io, sys
from unittest.mock import patch
import fuzz_support as support
root = Path(data["root"])
command = [sys.executable, "-c", "import sys; open(sys.argv[2], 'w').close(); sys.exit(int(sys.argv[3]))",
           "@IN@", "@OUT@", "0"]
result = []
with contextlib.redirect_stdout(io.StringIO()):
    for problems, status in [(None, "0"), ([], "0"), ([("eh-frame", "copied bytes")], "0"),
                             ([("reloc-target", "stray row")], "1"), ([("reloc-target", "stray row")], "0")]:
        command[-1] = status
        with patch.object(support.elf_verify, "check", return_value=problems):
            linked = support.run_mutation(str(root), {}, command, b"a")
        result.append([linked, sorted(path.read_text() for path in root.glob("crashes/MALFORMED_*.stderr"))])
assert not (root / "out.bin").exists()
"#,
        json!({"root": temp.path()}),
    );
    assert_eq!(result, json!([[true, []], [true, []], [true, []], [false, []], [false, ["[reloc-target] stray row"]]]));
}
