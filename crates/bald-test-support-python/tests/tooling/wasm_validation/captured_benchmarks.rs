use std::fs;
use std::path::PathBuf;

use serde_json::{Value, json};

use super::super::{evaluate, executable, python, successful, workspace};

const BUILDER: &str = r#"from pathlib import Path
import wasm_capture
root = Path(data)
builder = wasm_capture.Builder(root, {"node": sys.executable, "lld": sys.executable},
    {"bald": {"command": ["bald-wasm"]}, "wild": {"command": ["wild"], "omit_arguments": ["--strip-debug"]}})
"#;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn capture_keeps_ephemeral_inputs_and_expands_nested_response_files() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let capture = root.join("capture");
    fs::create_dir(&capture).unwrap();
    let [object, library, output, nested, response, linker] =
        ["input.o", "lib.a", "output.o", "nested.rsp", "input.rsp", "linker"].map(|name| root.join(name));
    fs::write(&object, b"object").unwrap();
    fs::write(&library, b"archive").unwrap();
    fs::write(&output, b"old output must not be captured").unwrap();
    fs::write(&nested, serde_json::to_string(&library).unwrap()).unwrap();
    fs::write(&response, format!("{} @{} -o {}", json!(object), json!(nested), json!(output))).unwrap();
    executable(&linker, "#!/bin/sh\nset -eu\ncat \"$1\" \"$2\" > \"$4\"\n");
    successful(
        python()
            .arg(workspace().join("scripts/fixtures/wasm-bench/capture-link.py"))
            .arg(format!("@{}", response.display()))
            .env("WASM_CAPTURE_DIRECTORY", &capture)
            .env("WASM_CAPTURE_LINKER", &linker),
    );
    assert_eq!(fs::read(&output).unwrap(), b"objectarchive");
    let args: Vec<PathBuf> = serde_json::from_slice(&fs::read(capture.join("arguments.json")).unwrap()).unwrap();
    for file in [object, library, response, nested] {
        fs::remove_file(file).unwrap();
    }
    assert_eq!(fs::read(&args[0]).unwrap(), b"object");
    assert_eq!(fs::read(&args[1]).unwrap(), b"archive");
    assert_eq!(args[2..], [PathBuf::from("-o"), output]);
    let objects = fs::read_dir(capture)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "o"))
        .count();
    assert_eq!(objects, 1);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn captured_application_keeps_entry_and_exports_and_partials_finalize_outside_timing() {
    let directory = tempfile::tempdir().unwrap();
    let capture = directory.path().join("capture");
    fs::create_dir(&capture).unwrap();
    let args = ["-flavor", "wasm", "--entry=_start", "--export=main", "--strip-debug", "-o", "output.wasm"];
    fs::write(capture.join("arguments.json"), serde_json::to_vec(&args).unwrap()).unwrap();
    let result = evaluate(
        &format!(
            "{BUILDER}{}",
            r#"
import wasm_capture_applications as apps
from contextlib import redirect_stdout
with redirect_stdout(sys.stderr):
    apps.add_application(builder, "rust-ripgrep", root / "capture", "ripgrep")
    builder.add("partial", ["input.o"], 42, partial=True)
result = [*builder.cases, sys.executable, str(wasm_capture.ROOT)]
"#
        ),
        json!(directory.path()),
    );
    assert_eq!(
        result[0]["arguments"]["bald"],
        json!(["--entry=_start", "--export=main", "--strip-debug", "--threads={threads}"])
    );
    assert_eq!(result[0]["arguments"]["wild"], json!(["--entry=_start", "--export=main", "--threads={threads}"]));
    assert!(
        result[0]["arguments"]
            .as_object()
            .unwrap()
            .values()
            .all(|args| { !args.as_array().unwrap().iter().any(|arg| arg == "--export=result") })
    );
    assert_eq!(result[0]["checks"][0]["stdout"], "ripgrep=ok\n");
    assert_eq!(result[1]["arguments"]["bald"], json!(["-r", "--strip-debug", "input.o", "--threads={threads}"]));
    let executable = result[2].as_str().unwrap();
    let root = PathBuf::from(result[3].as_str().unwrap());
    assert_eq!(
        result[1]["checks"][0]["command"],
        json!([
            executable,
            root.join("fixtures/wasm-bench/check-partial.py"),
            executable,
            executable,
            root.join("fixtures/wasm-bench/check.cjs"),
            "{output}",
            "42"
        ])
    );
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn offline_capture_rejects_missing_and_corrupted_sources() {
    let directory = tempfile::tempdir().unwrap();
    let check = format!(
        "{BUILDER}{}",
        r#"
builder.offline = True
try:
    builder.source("application", "https://invalid.example/source", "expected")
except ValueError as e:
    result = str(e)
else:
    result = None
"#
    );
    let root = directory.path();
    let probe = || evaluate(&check, json!(root));
    assert!(probe().as_str().unwrap().contains("offline source archive missing"));
    fs::write(root.join("application.tar.gz"), b"corrupted source").unwrap();
    assert!(probe().as_str().unwrap().contains("source checksum mismatch"));
    assert!(!root.join("application-source").exists());
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn wasi_application_contracts_include_errors_unicode_and_large_inputs() {
    let result = evaluate(
        r#"import runpy
from wasm_capture import ROOT
contracts = runpy.run_path(str(ROOT/"fixtures/wasm-bench/check-wasi-app.py"))["contracts"]
markdown, search = contracts("pulldown-cmark"), contracts("ripgrep")
try:
    contracts("unknown")
except ValueError as e:
    error = type(e).__name__
else:
    error = None
result = {"count": len(markdown), "large_input": len(markdown[1][1]), "markdown_error": markdown[-1][2],
          "search_error": search[-1][2:4], "search_unicode": search[1][3], "unknown": error}"#,
        Value::Null,
    );
    assert_eq!(result["count"], 4);
    assert!(result["large_input"].as_u64().unwrap() > 65_536);
    assert_eq!(result["markdown_error"], 1);
    assert_eq!(result["search_error"], json!([1, ""]));
    assert!(result["search_unicode"].as_str().unwrap().contains("αβγ"));
    assert_eq!(result["unknown"], "ValueError");
}
