use std::fs;
use std::io::ErrorKind;
use std::path::PathBuf;
use std::process::Command;

use serde_json::json;

use super::{evaluate, python, successful, workspace};

#[test]
#[ignore = "requires the validation Python toolchain"]
fn gold_gate_requires_candidate_coverage_and_only_updates_observed_passes() {
    let temporary = tempfile::tempdir().unwrap();
    let path = temporary.path().join("gate.txt");
    fs::write(&path, "native\ndwarf\n").unwrap();
    let result = evaluate(
        r#"from contextlib import redirect_stdout
from pathlib import Path
from gold_semantics import gate
path = Path(data)
def outcome(rows, *args):
    try:
        with redirect_stdout(sys.stderr):
            return gate({name: {"status": status} for name, status in rows.items()}, *args)
    except SystemExit:
        return "SystemExit"
result = [outcome({"native": "PASS"}), outcome({"native": "FAIL"}),
          outcome({"native": "PASS"}, path), outcome({"native": "PASS", "dwarf": "PASS"}, path),
          outcome({"a": "PASS", "b": "FAIL"}, path, True), path.read_text(),
          outcome({"b": "FAIL"}, path, True)]"#,
        json!(path),
    );
    assert_eq!(result, json!([0, 1, 1, 0, 0, "a\n", "SystemExit"]));
    fs::write(&path, "").unwrap();
    let empty = evaluate(
        r#"from contextlib import redirect_stdout
from pathlib import Path
from gold_semantics import gate
try:
    with redirect_stdout(sys.stderr):
        result = gate({"a": {"status": "PASS"}}, Path(data))
except SystemExit:
    result = "SystemExit""#,
        json!(path),
    );
    assert_eq!(empty, "SystemExit");
}

#[test]
#[ignore = "requires the validation Python toolchain and Clang"]
fn gold_loader_accepts_reference_image_and_rejects_each_bad_mapping() {
    if Command::new("clang").arg("--version").output().is_err_and(|error| error.kind() == ErrorKind::NotFound) {
        eprintln!("skipping: ELF validation controls require clang");
        return;
    }
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let source = root.join("probe.s");
    let object = root.join("probe.o");
    let image = root.join("probe");
    fs::write(&source, ".text\n.globl _start\n_start: ret\n").unwrap();
    successful(
        Command::new("clang")
            .args(["--target=x86_64-linux-gnu", "-x", "assembler", "-c"])
            .arg(source)
            .arg("-o")
            .arg(&object),
    );
    // Use the same LLD reference as the semantic harness and an interpreter
    // fixture at a real path. The linked images are only structurally inspected.
    let reference = successful(python().arg(workspace().join("scripts/reference_lld.py")).arg("ld.lld"));
    let reference = PathBuf::from(String::from_utf8(reference.stdout).unwrap().trim_end());
    let interpreter = root.join("probe.interpreter");
    successful(Command::new(&reference).args(["-e", "_start"]).arg(&object).arg("-o").arg(&interpreter));
    successful(
        Command::new(&reference)
            .args(["-pie", "-e", "_start"])
            .arg(format!("--dynamic-linker={}", interpreter.display()))
            .arg(&object)
            .arg("-o")
            .arg(&image),
    );

    let result = evaluate(
        r#"from pathlib import Path
from elf_facts import Elf
from gold_semantic_support import loader
image = Path(data).read_bytes()
valid = Elf(image)
loader(valid)
def variants():
    e = Elf(image)
    next(p for p in e.segments if p["type"] == 3)["filesz"] = 4097
    yield e
    e = Elf(image)
    next(p for p in e.segments if p["type"] == 1)["vaddr"] += 1
    yield e
    e = Elf(image)
    next(s for s in e.sections if s["name"] == ".text")["offset"] += 1
    yield e
    e = Elf(image)
    for p in e.segments:
        if p["type"] == 1:
            p["flags"] &= ~1
    yield e
    e = Elf(image)
    next(p for p in e.segments if p["type"] == 6)["vaddr"] += 4096
    yield e
def check(image):
    try:
        loader(image)
    except AssertionError as e:
        return str(e)
result = [check(image) for image in variants()]"#,
        json!(image),
    );
    let checks = result.as_array().unwrap();
    for (message, expected) in
        checks.iter().zip(["pathname limit", "incongruent LOAD", "wrong address", "permissions", "AT_PHDR"])
    {
        assert!(message.as_str().is_some_and(|message| message.contains(expected)), "{message}: {expected}");
    }
    assert_eq!(checks.len(), 5);
}
