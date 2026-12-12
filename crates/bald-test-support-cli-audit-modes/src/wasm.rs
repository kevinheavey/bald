//! Relocatable Wasm memory limits and page size against wasm-ld, and
//! invalid limits preserving the existing output.

use std::path::Path;

use bald_test_support_cli_audit_oracle::images::wasm_memory_type;
use bald_test_support_cli_audit_oracle::repr::{Repr, py_bool, py_tuple};
use bald_test_support_cli_audit_oracle::text::contains;
use bald_test_support_cli_audit_runner::{Args, FRONTENDS, SENTINEL, Task, read_bytes, remove, transport, write};

/// Whether `run` does anything for the driver.
pub fn applies(driver: &str) -> bool {
    driver == "wasm"
}

const VARIANTS: [(&[&str], Option<&str>); 10] = [
    (&[], None),
    (&["--initial-memory=262144"], None),
    (&["--max-memory=327680"], None),
    (&["--initial-heap=131072"], None),
    (&["--initial-memory=262144", "--no-growable-memory"], None),
    (&["--page-size=1", "--initial-memory=7", "--max-memory=9"], None),
    (&["--initial-memory=123"], Some("initial memory must be aligned")),
    (&["--max-memory=123"], Some("maximum memory must be aligned")),
    (&["--initial-heap=123"], Some("initial heap must be aligned")),
    (&["--initial-memory=262144", "--max-memory=196608"], Some("maximum memory too small")),
];

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let out = root.join("memory.o");
    for (flags, diagnostic) in VARIANTS {
        for imported in [false, true] {
            let imports: &[&str] = if imported { &["--import-memory"] } else { &[] };
            let args = Args::default().arg("-r").args(imports).args(flags).arg(obj).arg("-o").arg(&out);
            remove(&out);
            let reference = task.invoke(task.reference().args(&args.0), root, false);
            let expected = wasm_memory_type(read_bytes(&out).as_deref(), imported);
            let stderr = String::from_utf8_lossy(&reference.stderr).into_owned();
            match diagnostic {
                None if reference.failed() || expected.is_none() => {
                    return Err(format!("wasm-ld memory fixture failed for {}: {stderr}", py_tuple(flags)));
                }
                Some(diagnostic) if reference.ok() || !stderr.contains(diagnostic) => {
                    return Err(format!("wasm-ld did not reject {}: {stderr}", py_tuple(flags)));
                }
                None | Some(_) => {}
            }
            for (frontend, response) in FRONTENDS {
                write(&out, SENTINEL);
                let result = task.invoke(task.bald(frontend, false).args(&args.0), root, response);
                let case =
                    format!("{}/imported={}/{frontend}/{}", py_tuple(flags), py_bool(imported), transport(response));
                task.health(&case, &result);
                if let Some(diagnostic) = diagnostic {
                    task.check(
                        result.failed()
                            && contains(&result.stderr, diagnostic.as_bytes())
                            && read_bytes(&out).as_deref() == Some(SENTINEL),
                        "wasm-partial-memory-rejects-invalid",
                        &case,
                        &result,
                        &format!("expected {diagnostic} and preserved output"),
                    );
                } else {
                    let actual = wasm_memory_type(read_bytes(&out).as_deref(), imported);
                    task.check(
                        result.ok() && actual == expected,
                        "reference-wasm-memory-type",
                        &case,
                        &result,
                        &format!("wasm-ld {}, Bald {}", expected.repr(), actual.repr()),
                    );
                }
            }
        }
    }
    Ok(())
}
