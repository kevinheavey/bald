use std::fs;

use serde_json::json;

use super::evaluate;

#[test]
#[ignore = "requires the validation Python toolchain"]
fn host_space_keeps_both_the_byte_and_fraction_reserves() {
    // Available GiB, total GiB, minimum free GiB, and pending GiB.
    let cases = [
        (53, 464, 20, 0),
        (53, 464, 20, 10),
        (57, 464, 20, 10),
        (22, 100, 20, 3),
        (22, 100, 20, -1),
        (2, 10, 20, 0),
        (2, 10, 1, 0),
        (2, 40, 1, 0),
    ];
    let result = evaluate(
        r#"import bench_host
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
def measure(available, total, minimum, pending):
    gib = 1 << 30
    space = SimpleNamespace(f_bavail=available*gib, f_frsize=1, f_blocks=total*gib)
    with patch.object(bench_host.os, "statvfs", return_value=space):
        try:
            return bench_host.assert_output_space(Path("/output"), minimum*gib,
                                                  pending_bytes=(pending*gib if pending >= 0 else pending))
        except (RuntimeError, ValueError) as e:
            return [type(e).__name__, str(e)]
result = [measure(*case) for case in data]"#,
        json!(cases),
    );
    for index in [0, 2, 6] {
        assert!(result[index].is_object(), "{index}: {}", result[index]);
    }
    assert_eq!(result[2]["pending_bytes"], 10_u64 << 30);
    for index in [1, 3, 5, 7] {
        assert_eq!(result[index][0], "RuntimeError", "{index}: {}", result[index]);
    }
    assert_eq!(result[4][0], "ValueError");
    for (index, expected) in [(1, "after writing 10 GiB"), (5, "20 GiB"), (7, "10%")] {
        assert!(result[index][1].as_str().unwrap().contains(expected), "{}", result[index]);
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn host_guard_rejects_a_busy_timeout() {
    let result = evaluate(
        r#"import bench_host
from unittest.mock import patch
def check(busy):
    with patch.object(bench_host, "wait_for_quiet_host", return_value=busy):
        try:
            return bench_host.assert_quiet_host()
        except RuntimeError as e:
            return str(e)
result = [check(busy) for busy in data]"#,
        json!([1.01, 0.25]),
    );
    assert!(result[0].as_str().unwrap().contains("host remained busy"));
    assert_eq!(result[1], 0.25);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn host_guard_distinguishes_live_and_exited_compilers() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let child = root.join("123");
    fs::create_dir(&child).unwrap();
    fs::write(child.join("comm"), "rustc\n").unwrap();
    for (state, running) in
        [('Z', false), ('X', false), ('R', true), ('S', true), ('D', true), ('T', true), ('t', true)]
    {
        fs::write(child.join("stat"), format!("123 (rustc) {state} 1 0 0\n")).unwrap();
        let result = evaluate(
            r#"import bench_host
from pathlib import Path
from unittest.mock import patch
with patch.object(bench_host, "Path", return_value=Path(data)):
    try:
        result = bench_host.assert_no_compilers()
    except RuntimeError as e:
        result = str(e)"#,
            json!(root),
        );
        if running {
            assert!(result.as_str().unwrap().contains("123:rustc"), "{state}: {result}");
        } else {
            assert!(result.is_null(), "{state}: {result}");
        }
    }
}
