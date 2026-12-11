use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::evaluate;

fn bench(code: &str, input: Value) -> Value {
    evaluate(
        &format!(
            r#"
import os, subprocess
from pathlib import Path
from unittest.mock import patch
bench = load_script("bench-wasm-partial-size.py")
root = Path(data["root"])
{code}
"#
        ),
        input,
    )
}

#[test]
#[ignore = "requires managed Python"]
fn expands_nested_response_files() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("inner"), "\"an input.o\" --threads=2").unwrap();
    fs::write(root.join("outer"), format!("@{} -r", root.join("inner").display())).unwrap();
    let result = bench(
        "from script_support import expand_response_files\nresult = list(expand_response_files(data['args']))",
        json!({"root": root, "args": [format!("@{}", root.join("outer").display())]}),
    );
    assert_eq!(result, json!(["an input.o", "--threads=2", "-r"]));
}

fn capture(root: &Path, args: Value, direct: bool) -> Value {
    bench(
        r#"
environment = {"BALD_SIZE_CAPTURE": str(root), "BALD_SIZE_REAL": "/linker"}
with patch.dict(os.environ, environment), patch.object(bench.os, "execv") as execute:
    os.environ.pop("BALD_SIZE_DIRECT", None)
    if data["direct"]:
        os.environ["BALD_SIZE_DIRECT"] = "1"
    with patch.object(bench.sys, "argv", ["shim", *data["args"]]):
        bench.capture()
    result = [call.args for call in execute.call_args_list]
"#,
        json!({"root": root, "args": args, "direct": direct}),
    )
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
#[ignore = "requires managed Python"]
fn capture_preserves_inputs_and_identifies_combined_output() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let source = root.join("source.o");
    let combined = root.join("combined.o");
    fs::write(&source, b"input").unwrap();
    let calls = capture(root, json!(["-r", source, "-o", combined]), false);
    assert_eq!(calls, json!([["/linker", ["/linker", "-r", source, "-o", combined]]]));
    fs::write(&combined, b"partial").unwrap();
    capture(root, json!([combined, "-o", root.join("out.wasm")]), false);
    let partial = read_json(&root.join("partial.json"));
    let final_link = read_json(&root.join("final.json"));
    assert_eq!(fs::read(partial["arguments"][1].as_str().unwrap()).unwrap(), b"input");
    assert_eq!(final_link["arguments"], json!(["{combined}", "-o", "{output}"]));
}

#[test]
#[ignore = "requires managed Python"]
fn direct_capture_needs_no_partial_record() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let source = root.join("source.o");
    fs::write(&source, b"input").unwrap();
    capture(root, json!([source, "-o", root.join("out.wasm")]), true);
    let saved = read_json(&root.join("final.json"));
    assert!(!root.join("partial.json").exists());
    assert!(!saved["arguments"].as_array().unwrap().contains(&json!("{combined}")));
    assert_eq!(fs::read(saved["arguments"][0].as_str().unwrap()).unwrap(), b"input");
}

fn measure(root: &Path, direct: bool, output: &str, baseline: bool) -> Value {
    let stages = if direct {
        json!({"final": {"arguments": ["input.o", "-o", "{output}"]}})
    } else {
        json!({"partial": {"arguments": ["-r", "-o", "{output}"]},
               "final": {"arguments": ["{combined}", "-o", "{output}"]}})
    };
    bench(
        r#"
from itertools import count
calls = []
clock = count(step=0.125)
def run(command, **kwargs):
    if command[0] == "perf":
        Path(command[command.index("-o") + 1]).write_text("123,,instructions:u,1,100.00\n")
        command = command[command.index("--") + 1:]
    calls.append(command)
    contents = {"stable": "output", "unstable": str(len(calls)), "linker": command[0]}[data["output"]]
    Path(command[command.index("-o") + 1]).write_bytes(contents.encode())
with patch.object(bench.subprocess, "run", side_effect=run), \
     patch.object(bench.time, "perf_counter", side_effect=clock.__next__):
    try:
        before = Path("/baseline") if data["baseline"] else None
        result = [bench.measure(data["stages"], Path("/linker"), root, {}, 3, 3, before), calls]
    except RuntimeError as error:
        result = [type(error).__name__, str(error)]
"#,
        json!({"root": root, "stages": stages, "output": output, "baseline": baseline}),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn stage_measurement_sums_counters_and_controls_linker_policy() {
    let temp = tempfile::tempdir().unwrap();
    let result = measure(temp.path(), false, "stable", true);
    let report = &result[0];
    for (name, stages) in report["commands"].as_object().unwrap() {
        assert_eq!(stages["partial"].as_array().unwrap().contains(&json!("--merge-data-segments")), name != "after");
        assert!(!stages["final"].as_array().unwrap().contains(&json!("--merge-data-segments")));
        assert_eq!(stages["partial"][0], if name == "after" { "/linker" } else { "/baseline" });
    }
    for result in report["results"].as_object().unwrap().values() {
        assert_eq!(result["combined"]["instructions"], json!([246, 246, 246]));
        let sum: Vec<_> = result["partial"]["elapsed_seconds"]
            .as_array()
            .unwrap()
            .iter()
            .zip(result["final"]["elapsed_seconds"].as_array().unwrap())
            .map(|(partial, final_link)| partial.as_f64().unwrap() + final_link.as_f64().unwrap())
            .collect();
        assert_eq!(result["combined"]["elapsed_seconds"], json!(sum));
    }
    assert_eq!(result[1].as_array().unwrap().len(), 3 * 3 * 3 * 2 + 2);
    assert_eq!(report["same_policy_output_verified"], true);
}

#[test]
#[ignore = "requires managed Python"]
fn direct_measurement_has_no_partial_stage_or_policy_flag() {
    let temp = tempfile::tempdir().unwrap();
    let result = measure(temp.path(), true, "stable", true);
    for call in result[1].as_array().unwrap() {
        assert!(!call.as_array().unwrap().contains(&json!("--merge-data-segments")));
    }
    for result in result[0]["results"].as_object().unwrap().values() {
        assert_eq!(result.as_object().unwrap().keys().map(String::as_str).collect::<Vec<_>>(), ["combined", "final"]);
        assert_eq!(result["combined"]["elapsed_seconds"], result["final"]["elapsed_seconds"]);
    }
}

#[test]
#[ignore = "requires managed Python"]
fn measurement_rejects_unstable_output_and_changed_bytes_under_same_policy() {
    let temp = tempfile::tempdir().unwrap();
    let result = measure(temp.path(), false, "unstable", false);
    assert_eq!(result[0], "RuntimeError");
    assert!(result[1].as_str().unwrap().contains("unstable output"), "{result}");
    for direct in [false, true] {
        let temp = tempfile::tempdir().unwrap();
        let result = measure(temp.path(), direct, "linker", true);
        assert_eq!(result[0], "RuntimeError");
        assert!(result[1].as_str().unwrap().contains("changed bytes for the same policy"), "{result}");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn library_provenance_tracks_only_libraries_and_detects_changes() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let archive = root.join("libx.a");
    let stub = root.join("libx.so");
    fs::write(&archive, b"archive").unwrap();
    fs::write(&stub, b"stub").unwrap();
    fs::write(root.join("unrelated.txt"), b"not a library").unwrap();
    let stages =
        json!({"partial": {"arguments": ["-L", root]}, "final": {"arguments": [format!("-L{}", root.display())]}});
    let snapshot = || bench("result = bench.library_snapshot(data['stages'])", json!({"root": root, "stages": stages}));
    let before = snapshot();
    assert_eq!(
        before.as_object().unwrap().keys().map(String::as_str).collect::<Vec<_>>(),
        [archive.to_str().unwrap(), stub.to_str().unwrap()]
    );
    fs::write(archive, b"changed").unwrap();
    assert_ne!(before, snapshot());
}
