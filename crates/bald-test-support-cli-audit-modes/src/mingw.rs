//! GNU MinGW output-mode permutations: a DLL header and default exports are
//! separate decisions in GNU PE, and both are compared with the
//! cross-linker.

use std::path::Path;

use bald_test_support_cli_audit_oracle::images::pe_image_mode;
use bald_test_support_cli_audit_oracle::repr::{Repr, py_tuple};
use bald_test_support_cli_audit_runner::{Args, FRONTENDS, Task, read_bytes, remove, transport};

use crate::permutations;

/// Whether `run` does anything for the driver.
pub fn applies(driver: &str) -> bool {
    driver == "mingw-gnu"
}

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    let out = root.join("output-mode.exe");
    let switches = ["--dll", "-shared", "-pie", "-no-pie"];
    let mut sequences: Vec<Vec<&str>> = vec![vec![]];
    for length in 1..=3 {
        sequences.extend(
            permutations(switches.len(), length)
                .into_iter()
                .map(|order| order.into_iter().map(|index| switches[index]).collect()),
        );
    }
    for flags in &sequences {
        for exports in [&[][..], &["--exclude-all-symbols"]] {
            let args = Args::default().args(&driver.flags).args(flags).args(exports).arg(obj).arg("-o").arg(&out);
            remove(&out);
            let reference = task.invoke(task.reference().args(&args.0), root, false);
            let expected = pe_image_mode(read_bytes(&out).as_deref());
            if reference.failed() || expected.is_none() {
                return Err(format!(
                    "GNU MinGW output mode fixture failed for {}: {}",
                    py_tuple(flags),
                    String::from_utf8_lossy(&reference.stderr)
                ));
            }
            let named: Vec<&str> = flags.iter().chain(exports).copied().collect();
            for (frontend, response) in FRONTENDS {
                remove(&out);
                let p = task.invoke(task.bald(frontend, false).args(&args.0), root, response);
                let case = format!("{}/{frontend}/{}", py_tuple(&named), transport(response));
                let actual = pe_image_mode(read_bytes(&out).as_deref());
                task.health(&case, &p);
                task.check(
                    p.ok() && actual == expected,
                    "reference-pe-output-mode",
                    &case,
                    &p,
                    &format!("(DLL bit, named export count): GNU {}, Bald {}", expected.repr(), actual.repr()),
                );
            }
        }
    }
    Ok(())
}
