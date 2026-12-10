use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{evaluate_with, workspace};

fn cross(code: &str, input: Value) -> Value {
    let mut command = bald_test_support_python::uv();
    command
        .args([
            "run",
            "--managed-python",
            "--python",
            "3.13",
            "--no-project",
            "--with",
            "unicorn==2.1.4",
            "python",
            "-B",
        ])
        .env("PYTHONPATH", workspace().join("scripts"));
    evaluate_with(&mut command, code, input)
}

fn image(symbol: &[u8], code: &[u8], memory: u64) -> Vec<u8> {
    let mut data = vec![0; 512];
    let mut put = |offset: usize, width: usize, value: u64| {
        data[offset..offset + width].copy_from_slice(&value.to_le_bytes()[..width]);
    };
    for (i, word) in [0xfeedfacf, 0x1000007, 3, 2, 2, 176, 0, 0].into_iter().enumerate() {
        put(i * 4, 4, word);
    }
    for (offset, width, value) in [
        (32, 4, 0x19),
        (36, 4, 152),
        (56, 8, 0x1000),
        (64, 8, memory),
        (80, 8, 512),
        (88, 4, 7),
        (92, 4, 5),
        (96, 4, 1),
        (136, 8, 0x1100),
        (144, 8, code.len() as u64),
        (152, 4, 256),
        (168, 4, 0x80000400),
        (184, 4, 2),
        (188, 4, 24),
        (192, 4, 272),
        (196, 4, 1),
        (200, 4, 288),
        (204, 4, symbol.len() as u64 + 2),
        (272, 4, 1),
        (276, 1, 0xf),
        (277, 1, 1),
        (280, 8, 0x1100),
    ] {
        put(offset, width, value);
    }
    data[40..46].copy_from_slice(b"__TEXT");
    data[104..110].copy_from_slice(b"__text");
    data[120..126].copy_from_slice(b"__TEXT");
    data[256..256 + code.len()].copy_from_slice(code);
    data[289..289 + symbol.len()].copy_from_slice(symbol);
    data
}

const RETURN_42: &[u8] = b"\xb8\x2a\0\0\0\xc3";

fn run_image(path: &Path, bytes: &[u8], arch: &str, expected: u32) -> Value {
    fs::write(path, bytes).unwrap();
    cross(
        r#"
from pathlib import Path
from ld64_cross_support import Image
try:
    result = Image(Path(data[0])).runtime(data[1], data[2])
except (AssertionError, RuntimeError) as error:
    result = [type(error).__name__, str(error)]
"#,
        json!([path, arch, expected]),
    )
}

fn assert_error(result: Value, kind: &str, message: &str) {
    assert_eq!(result[0], kind, "{result}");
    assert!(result[1].as_str().unwrap().contains(message), "{result}");
}

#[test]
#[ignore = "requires managed Python and Unicorn"]
fn missing_or_failing_assertions_fail_the_gate() {
    let temp = tempfile::tempdir().unwrap();
    let expected = temp.path().join("expected.txt");
    let result = cross(
        r#"
from contextlib import redirect_stdout
from pathlib import Path
suite = load_script("difftest-ld64-cross.py")
expected = Path(data[0])
initial = data[1]
with redirect_stdout(sys.stderr):
    result = [
        suite.assertion_gate(expected.parent, initial, expected, True),
        suite.assertion_gate(expected.parent, initial, expected),
        suite.assertion_gate(expected.parent, data[2], expected),
        suite.assertion_gate(expected.parent, data[3], expected),
    ]
    try:
        result.append(suite.assertion_gate(expected.parent, {}, expected, True))
    except SystemExit:
        result.append("SystemExit")
"#,
        json!([
            expected,
            {"lld-also-fails": {"status": "PASS"}, "shared": {"status": "PASS"}},
            {"lld-also-fails": {"status": "FAIL"}, "shared": {"status": "PASS"}},
            {"shared": {"status": "PASS"}},
        ]),
    );
    assert_eq!(result, json!([0, 0, 1, 1, "SystemExit"]));
    assert_eq!(fs::read_to_string(expected).unwrap(), "lld-also-fails\nshared\n");
}

#[test]
#[ignore = "requires managed Python, Unicorn, and llvm-nm"]
fn real_macho_code_executes_and_wrong_results_fail() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("image");
    let bytes = image(b"_main", RETURN_42, 4096);
    assert_eq!(run_image(&path, &bytes, "x86_64", 42)["result"], 42);
    assert_error(run_image(&path, &bytes, "x86_64", 43), "AssertionError", "expected 43");
}

#[test]
#[ignore = "requires managed Python, Unicorn, and llvm-nm"]
fn incremental_entry_default_executes() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("image");
    fs::write(&path, image(b"_entry", RETURN_42, 4096)).unwrap();
    assert_eq!(
        cross(
            r#"
from pathlib import Path
from ld64_cross_support import audit
result = audit.native_run(Path(data), audit.Target("test", "macho", "", "x86_64"), "llvm-nm")
"#,
            json!(path),
        ),
        42,
    );
}

#[test]
#[ignore = "requires managed Python, Unicorn, and llvm-nm"]
fn execution_rejects_incompatible_images_and_unsupported_behavior() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("image");
    let mut imports = image(b"_main", RETURN_42, 4096);
    imports[276..288].fill(0);
    imports[276] = 1;
    for (bytes, arch, kind, message) in [
        (image(b"_main", RETURN_42, 4096), "arm64", "AssertionError", "CPU type"),
        (image(b"_main", b"\xeb\xfe", 4096), "x86_64", "RuntimeError", "instruction budget"),
        (image(b"_main", b"\x0f\x05\xb8\x2a\0\0\0\xc3", 4096), "x86_64", "RuntimeError", "OS services"),
        (imports, "x86_64", "AssertionError", "self-contained"),
        (image(b"_main", RETURN_42, 65 * 1024 * 1024), "x86_64", "AssertionError", "64 MiB"),
    ] {
        assert_error(run_image(&path, &bytes, arch, 42), kind, message);
    }
}

#[test]
#[ignore = "requires managed Python and Unicorn"]
fn truncated_symbol_tables_and_load_commands_fail() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("image");
    let mut bytes = image(b"_main", RETURN_42, 4096);
    bytes[204..208].copy_from_slice(&99999u32.to_le_bytes());
    assert_error(run_image(&path, &bytes, "x86_64", 42), "AssertionError", "symbol tables exceed file");
    assert_error(run_image(&path, &bytes[..100], "x86_64", 42), "AssertionError", "load commands exceed file");
}

#[test]
#[ignore = "requires managed Python and Unicorn"]
fn adaptations_apply_only_to_reviewed_fixture_copies() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let original = root.join("zero-fill");
    let unreviewed = root.join("unreviewed");
    let text = "#include <stdio.h>\nint main(void){return 0;}\n";
    fs::create_dir(&original).unwrap();
    fs::create_dir(&unreviewed).unwrap();
    for directory in [&original, &unreviewed] {
        fs::write(directory.join("test.c"), text).unwrap();
    }
    let result = cross(
        r#"
from pathlib import Path
from ld64_cross_support import Fixture
root = Path(data)
adapted = Fixture(root / "zero-fill", root / "adapted", "arm64")
untouched = Fixture(root / "unreviewed", root / "untouched", "arm64")
result = [str(adapted.directory), adapted.adaptations, str(untouched.directory), untouched.adaptations]
"#,
        json!(root),
    );
    assert_eq!(fs::read_to_string(original.join("test.c")).unwrap(), text);
    assert!(
        !fs::read_to_string(Path::new(result[0].as_str().unwrap()).join("source/test.c")).unwrap().contains("stdio.h")
    );
    assert_eq!(result[1], json!(["test.c: removed unused stdio.h include"]));
    assert_eq!(fs::read_to_string(Path::new(result[2].as_str().unwrap()).join("source/test.c")).unwrap(), text);
    assert_eq!(result[3], json!([]));
}
