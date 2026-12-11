use std::fs;
use std::path::PathBuf;

use serde_json::{Value, json};

use super::super::evaluate;

const LOAD: &str = r#"from pathlib import Path
from unittest.mock import patch
import importlib.util
import script_support
spec = importlib.util.spec_from_file_location("bench_pe", Path(script_support.__file__).with_name("bench-pe.py"))
bench = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = bench
spec.loader.exec_module(bench)
"#;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn pe_benchmark_selects_reference_and_driver_specific_flags() {
    let temporary = tempfile::tempdir().unwrap();
    let explicit = temporary.path().join("lld-link.exe");
    fs::write(&explicit, b"").unwrap();
    let result = evaluate(
        &format!(
            "{LOAD}{}",
            r#"
calls = []
with patch.object(bench, "reference_lld", side_effect=lambda flavor: calls.append(flavor) or "/ref/lld-link"):
    default = bench.lld_link(None)
    explicit = bench.lld_link(Path(data))
parsed = bench.parser().parse_args(["--candidate", "b.exe", "--lld-link", "x.exe"])
root = Path("C:/bench")
response, output = root/"inputs.rsp", root/"out.exe"
commands = [bench.link_command(bench.Arm(label, root/name, kind), output, response, debug, large)
            for label, name, kind, debug, large in [("candidate","bald.exe","bald",True,False),
             ("rad","radlink.exe","rad",True,True), ("lld","lld-link.exe","lld",False,False)]]
result = {"default": str(default), "explicit": str(explicit), "calls": calls,
          "parsed": str(parsed.lld_link), "plain": bench.comparison_limitations(False),
          "debug": bench.comparison_limitations(True), "commands": [list(map(str, c)) for c in commands]}
"#
        ),
        json!(explicit),
    );
    assert_eq!(result["default"], "/ref/lld-link");
    assert_eq!(result["explicit"], json!(explicit));
    assert_eq!(result["calls"], json!(["lld-link"]));
    assert_eq!(result["parsed"], "x.exe");
    assert_eq!(result["plain"].as_array().unwrap().len(), 1);
    assert!(
        result["debug"].as_array().unwrap().iter().any(|line| line
            .as_str()
            .unwrap()
            .contains("Full-debug application equivalence has not yet been validated"))
    );
    let [bald, rad, lld]: [Vec<String>; 3] = serde_json::from_value(result["commands"].clone()).unwrap();
    for flag in ["--no-fork", "--no-gc-sections", "--icf=none", "--pdb=C:/bench/out.pdb"] {
        assert!(bald.iter().any(|arg| arg == flag), "{flag}: {bald:?}");
    }
    assert_eq!(bald.last().map(String::as_str), Some("@C:/bench/inputs.rsp"));
    for flag in ["/rad_large_pages", "/opt:noref", "/opt:noicf"] {
        assert!(rad.iter().any(|arg| arg == flag), "{flag}: {rad:?}");
    }
    for flag in ["/nologo", "/incremental:no"] {
        assert!(!rad.iter().any(|arg| arg == flag));
    }
    for flag in ["/nologo", "/incremental:no", "/opt:noref", "/opt:noicf"] {
        assert!(lld.iter().any(|arg| arg == flag), "{flag}: {lld:?}");
    }
    assert!(!lld.iter().any(|argument| argument.starts_with("/pdb:")));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn pe_benchmark_removes_all_old_outputs_and_reuses_cached_workload() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let compiler = root.join("clang.exe");
    fs::write(&compiler, b"fake compiler").unwrap();
    let outputs = ["image.exe", "image.exe.bald-cache", "image.pdb", ".image.exe.bald-cache.d/image.exe.bald-cache"];
    fs::create_dir(root.join(".image.exe.bald-cache.d")).unwrap();
    for name in outputs {
        fs::write(root.join(name), b"output").unwrap();
    }
    let result = evaluate(
        &format!(
            "{LOAD}{}",
            r#"
from contextlib import redirect_stdout
root, clang = map(Path, data)
bench.remove_outputs(root/"image.exe")
calls = []
def compile(command, **kwargs):
    calls.append(command)
    Path(command[-1]).write_bytes(b"coff")
    return None, ""
with patch.object(bench, "run", side_effect=compile), redirect_stdout(sys.stderr):
    paths, meta = bench.prepare_workload(root, clang, objects=2, debug_info=False)
    initial = len(calls)
    calls.clear()
    cached, cached_meta = bench.prepare_workload(root, clang, objects=2, debug_info=False)
result = [initial, list(map(str, paths)), meta, len(calls), list(map(str, cached)), cached_meta]
"#
        ),
        json!([root, compiler]),
    );
    for name in outputs.into_iter().chain([".image.exe.bald-cache.d"]) {
        assert!(!root.join(name).exists(), "{name}");
    }
    assert_eq!(result[0], 3);
    let paths: Vec<PathBuf> = serde_json::from_value(result[1].clone()).unwrap();
    assert!(!paths.is_empty() && paths.iter().all(|path| path.is_file()));
    assert_eq!(result[2]["objects"], Value::from(2));
    assert_eq!(result[3], 0);
    assert_eq!(result[1], result[4]);
    assert_eq!(result[2], result[5]);
}
