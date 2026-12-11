use std::fs;

use serde_json::{Value, json};

use super::super::evaluate;

fn cycle(route: &str, matching: bool, results: [(i32, &str); 2]) -> Value {
    json!({
        "stderr": format!("bald: {route}-link: 0.1 ms"),
        "inc": "retained layout",
        "cold": if matching { "retained layout" } else { "scratch layout" },
        "outcomes": results,
    })
}

fn accepted(route: &str, matching: bool) -> Value {
    cycle(route, matching, [(0, "same workload\n"), (0, "same workload\n")])
}

fn simulate(cycles: &[Value]) -> Value {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("session")).unwrap();
    let result = evaluate(
        r#"
from pathlib import Path
import contextlib, io, subprocess
from unittest.mock import patch
root, cycles = Path(data["root"]), data["cycles"]
runner = load_script("fuzz-incremental-lua.py")
sessions = []

class FakeSession:
    def __init__(self, args, bald):
        self.src = args.lua_src
        self.work = root / "session"
        self.files = ["unit.c"]
        self.cc = "cc"
        self.step = -1
        self.runs = []
        self.links = []
        sessions.append(self)

    def compile(self, name):
        pass

    def sh(self, command):
        return subprocess.CompletedProcess([], 0, "", "")

    def edit(self):
        self.step += 1
        return "unit.c", f"edit {self.step}"

    def link(self, output, cache):
        self.links.append((output, cache))
        stderr = ""
        if self.step >= 0:
            cycle = cycles[self.step]
            (self.work / output).write_bytes(cycle[output].encode())
            if cache:
                stderr = cycle["stderr"]
        return subprocess.CompletedProcess([], 0, "", stderr)

    def run(self, output):
        self.runs.append((self.step, output))
        return cycles[self.step]["outcomes"][output == "cold"]

args = ["fuzz-incremental-lua.py", "--seed", "1", "--steps", str(len(cycles)),
        "--bald", str(root / "bald"), "--lua-src", str(root / "lua"), "--work", str(root)]
stdout = io.StringIO()
with patch.object(sys, "argv", args), \
     patch.object(runner, "require_tools"), \
     patch.object(runner, "resolve_seed", side_effect=lambda args: args), \
     patch.object(runner, "Session", FakeSession), \
     contextlib.redirect_stdout(stdout):
    code = runner.main()
result = {"code": code, "stdout": stdout.getvalue(),
          "sessions": [{"links": session.links, "runs": session.runs} for session in sessions]}
"#,
        json!({"root": root, "cycles": cycles}),
    );
    assert_eq!(result["sessions"].as_array().unwrap().len(), 1);
    assert_eq!(result["sessions"][0]["links"][0], json!(["inc", true]));
    result
}

fn outcome(value: &Value, code: i32, runs: usize, message: &str) {
    assert_eq!(value["code"], code, "{}", value["stdout"]);
    assert_eq!(value["sessions"][0]["runs"].as_array().unwrap().len(), runs);
    assert!(value["stdout"].as_str().unwrap().contains(message), "{value}");
}

#[test]
#[ignore = "requires managed Python"]
fn replace_then_patch_allows_relocated_bytes_until_a_new_full_link() {
    let patched = simulate(&[accepted("replace", false), accepted("patch", false)]);
    outcome(&patched, 0, 4, "ok 1");
    assert!(patched["stdout"].as_str().unwrap().contains("replace-link"));
    let cycles: Vec<_> =
        ["replace", "null", "patch", "null", "patch"].iter().map(|route| accepted(route, false)).collect();
    outcome(&simulate(&cycles), 0, 10, "ok 1");
    let reset = simulate(&[accepted("replace", false), accepted("full", true), accepted("patch", false)]);
    outcome(&reset, 1, 6, "not byte-identical");
    assert!(reset["stdout"].as_str().unwrap().contains("step 2"));
}

#[test]
#[ignore = "requires managed Python"]
fn fresh_patch_requires_exact_bytes_and_reads_the_untruncated_route() {
    outcome(&simulate(&[accepted("patch", false)]), 1, 2, "not byte-identical");
    let mut patch = accepted("patch", false);
    patch["stderr"] =
        json!(format!("bald: incremental re-place declined: {}\nbald: patch-link: 0.1 ms", "x".repeat(300)));
    outcome(&simulate(&[patch]), 1, 2, "not byte-identical");
    outcome(&simulate(&[accepted("patch", true)]), 0, 2, "ok 1");
}

#[test]
#[ignore = "requires managed Python"]
fn a_failed_or_different_runtime_is_a_finding_even_after_replacement() {
    for code in [1, -11, 139] {
        let bad = cycle("patch", true, [(code, "same failure"), (code, "same failure")]);
        outcome(&simulate(&[bad]), 1, 2, "programs failed");
    }
    for (retained, scratch) in [(1, 0), (0, 1)] {
        let failed = cycle("patch", true, [(retained, "same"), (scratch, "same")]);
        outcome(&simulate(&[failed]), 1, 2, "programs failed");
    }
    let difference = simulate(&[accepted("replace", false), cycle("patch", false, [(0, "cached"), (0, "scratch")])]);
    outcome(&difference, 1, 4, "programs differ");
}
