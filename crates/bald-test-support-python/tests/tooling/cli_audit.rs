use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{evaluate, executable, python};

#[test]
#[ignore = "requires the validation Python toolchain"]
fn cli_audit_finds_gnu_metavariables_without_counting_prose_or_optional_values() {
    let text = "\
Options:
  -e ADDRESS, --entry ADDRESS Set start address
  --section-start SECTION=ADDRESS Set address of named section
  --sysroot=<DIRECTORY>       Override the default sysroot location
  --base_file <basefile>      Generate a base file for rebasing
  -G SIZE, --gpsize SIZE      Small data size (if no size, same as --shared)
  --build-id[=STYLE]          Generate build ID note
  --allow-multiple-definition Allow multiple definitions
  --dynamic-list-cpp-typeinfo Use C++ typeinfo dynamic list
  -M, --print-map             Print map file on standard output
";
    let result = evaluate(r#"result = load_script("difftest-cli.py").gnu_operand_options(data)"#, json!(text));
    assert_eq!(
        result,
        json!({"-e": 1, "--entry": 1, "--section-start": 1, "--sysroot": 1, "--gpsize": 1, "--base-file": 1})
    );
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn cli_audit_counts_llvm_multiarg_operands() {
    let directory = tempfile::tempdir().unwrap();
    fs::write(
        directory.path().join("macho.txt"),
        "# pinned schema\n0 -flag\n1 -map\n2 -joined=\n3 -o\n7 -platform_version\n",
    )
    .unwrap();
    let result = evaluate(
        r#"from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
audit = load_script("difftest-cli.py")
with patch.object(audit, "SCHEMAS", Path(data)):
    result = dict(audit.operand_options(SimpleNamespace(name="macho", schema="macho")))"#,
        json!(directory.path()),
    );
    let options = result.as_object().unwrap();
    for (name, count) in [("-platform_version", 3), ("-map", 1), ("-o", 1)] {
        assert_eq!(options[name], count);
    }
    assert!(!options.contains_key("-flag") && !options.contains_key("-joined="));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn cli_audit_reports_naive_operand_scanning_for_both_transports_and_frontends() {
    let directory = tempfile::Builder::new().prefix("cli audit '").tempdir().unwrap();
    // This stand-in deliberately ignores option arity.
    let mock = r#"
import pathlib, shlex, sys
args = []
for arg in sys.argv[1:]:
    args.extend(shlex.split(pathlib.Path(arg[1:]).read_text()) if arg.startswith("@") else [arg])
if "--help" in args or "--version" in args:
    print("info that should have been an operand")
    sys.exit(0)
if "--personality=invalid" in args:
    sys.stderr.write("--personality was removed\n")
    sys.exit(1)
if "-mwasm32" in args:
    sys.stderr.write("unsupported WebAssembly option\n")
    sys.exit(1)
color = False
for arg in args:
    if arg == "--color-diagnostics=always": color = True
    if arg == "--color-diagnostics=never": color = False
sys.stderr.write(("\x1b[31m" if color else "") + "error: rejected\n")
sys.exit(1)
"#;
    let interpreter = python();
    for name in ["bald", "bald-elf"] {
        executable(&directory.path().join(name), &format!("#!{}\n{mock}", interpreter.get_program().to_str().unwrap()));
    }
    let result = evaluate(
        r#"import os
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
cli = load_script("difftest-cli.py")
root = Path(data)
driver = SimpleNamespace(name="elf-lld", package="bald-elf", flavor="ld.lld", flags=())
audit = cli.Audit(root, root, 5)
audit.current = driver
with patch.object(cli, "operand_options", return_value=[("-o", 1)]):
    audit.operands(driver, root)
result = [audit.invocations, [{"contract": finding["contract"], "response": finding.get("response"),
    "driver": os.fsdecode(finding["command"][0]) if finding.get("command") else None}
    for finding in audit.findings]]"#,
        json!(directory.path()),
    );
    assert_eq!(result[0], 24);
    let findings = result[1].as_array().unwrap();
    for contract in [
        "operand-does-not-change-color",
        "operand-does-not-exit-successfully",
        "operand-does-not-print-info",
        "operand-is-not-a-removed-switch",
        "operand-does-not-select-wasm",
    ] {
        let cases: Vec<&Value> = findings.iter().filter(|finding| finding["contract"] == contract).collect();
        let transports: BTreeSet<_> = cases.iter().map(|case| case["response"].as_bool().unwrap()).collect();
        let drivers: BTreeSet<_> = cases
            .iter()
            .map(|case| Path::new(case["driver"].as_str().unwrap()).file_name().unwrap().to_str().unwrap())
            .collect();
        assert_eq!(transports, BTreeSet::from([false, true]), "{contract}");
        assert_eq!(drivers, BTreeSet::from(["bald", "bald-elf"]), "{contract}");
    }
    assert!(!findings.iter().any(|finding| finding["contract"] == "no-crash-or-timeout"));
}
