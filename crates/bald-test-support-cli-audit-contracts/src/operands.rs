//! Every operand position, Mach-O's multiargument flags included, filled
//! with a flag-looking value. Both color directions run: a literal must
//! neither enable nor disable a real setting, and an info literal must never
//! short-circuit an error.

use std::path::Path;

use bald_test_support_cli_audit_oracle::text::{contains, has_ansi};
use bald_test_support_cli_audit_runner::{FRONTENDS, Task, transport};

const PAYLOADS: [(&str, bool, &[&str]); 6] = [
    ("--color-diagnostics=always", false, &[]),
    ("--color-diagnostics=never", true, &["--color-diagnostics=always"]),
    ("--help", false, &[]),
    ("--version", false, &[]),
    ("--personality=invalid", false, &[]),
    ("-mwasm32", false, &[]),
];

/// The commands one option's operands take: 24 for each position.
pub fn invocations(count: usize) -> usize {
    count * PAYLOADS.len() * FRONTENDS.len()
}

/// Audit `options`, a slice of the driver's operand inventory.
pub fn run(task: &mut Task<'_>, root: &Path, options: &[(String, usize)]) {
    for (option, count) in options {
        if matches!(option.as_str(), "-Xlink" | "--Xlink") {
            continue; // These operands deliberately forward linker switches.
        }
        for position in 0..*count {
            for (payload, color, prefix) in PAYLOADS {
                let mut values = vec!["audit-operand"; *count];
                values[position] = payload;
                let case = format!("{option}[{position}]={payload}");
                for (frontend, response) in FRONTENDS {
                    let command = task
                        .bald(frontend, false)
                        .args(&task.driver.flags)
                        .args(prefix)
                        .arg(option)
                        .args(&values)
                        .arg("--cli-audit-unknown");
                    let p = task.invoke(command, root, response);
                    let case = format!("{case}/{frontend}/{}", transport(response));
                    task.health(&case, &p);
                    task.check(p.failed(), "operand-does-not-exit-successfully", &case, &p, "");
                    task.check(has_ansi(&p.stderr) == color, "operand-does-not-change-color", &case, &p, "");
                    task.check(p.stdout.is_empty(), "operand-does-not-print-info", &case, &p, "");
                    if payload == "--personality=invalid" {
                        let removed = contains(&p.stderr, b"--personality was removed");
                        task.check(!removed, "operand-is-not-a-removed-switch", &case, &p, "");
                    }
                    if payload == "-mwasm32" && task.driver.name != "wasm" {
                        let wasm = contains(&p.stderr, b"WebAssembly") || contains(&p.stderr, b"use bald-wasm");
                        task.check(!wasm, "operand-does-not-select-wasm", &case, &p, "");
                    }
                }
            }
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::collections::BTreeSet;
    use std::os::unix::fs::PermissionsExt;
    use std::time::Duration;

    use bald_test_support_cli_audit_oracle::drivers::Driver;
    use bald_test_support_cli_audit_runner::Audit;

    use super::*;

    // A stand-in that deliberately ignores option arity: it reacts to any
    // flag-looking word, in its arguments or its response file.
    const MOCK: &str = r#"#!/bin/sh
text=""
for arg in "$@"; do
  case "$arg" in
    @*) text="$text $(cat "${arg#@}")" ;;
    *) text="$text $arg" ;;
  esac
done
case "$text" in *--help*|*--version*) echo "info that should have been an operand"; exit 0 ;; esac
case "$text" in *--personality=invalid*) echo "--personality was removed" >&2; exit 1 ;; esac
case "$text" in *-mwasm32*) echo "unsupported WebAssembly option" >&2; exit 1 ;; esac
color=""
case "$text" in
  *--color-diagnostics=never*) ;;
  *--color-diagnostics=always*) color=$(printf '\033[31m') ;;
esac
printf '%serror: rejected\n' "$color" >&2
exit 1
"#;

    #[test]
    fn naive_operand_scanning_is_reported_for_both_transports_and_frontends() {
        let directory = tempfile::Builder::new().prefix("cli audit '").tempdir().unwrap();
        let root = directory.path();
        for name in ["bald", "bald-elf"] {
            let path = root.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
            std::fs::write(&path, MOCK).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        let driver = Driver {
            name: "elf-lld",
            package: "bald-elf",
            flavor: "ld.lld",
            target: "",
            flags: vec![],
            schema: "elf",
            reference: "unused".into(),
            warning: vec![],
            fatal: vec![],
            nonfatal: vec![],
            quiet: vec![],
        };
        let audit = Audit::new(root.to_path_buf(), root.to_path_buf(), Duration::from_secs(5));
        let mut task = Task::new(&audit, &driver);
        run(&mut task, root, &[("-o".to_owned(), 1)]);
        assert_eq!(task.invocations, invocations(1));
        for contract in [
            "operand-does-not-change-color",
            "operand-does-not-exit-successfully",
            "operand-does-not-print-info",
            "operand-is-not-a-removed-switch",
            "operand-does-not-select-wasm",
        ] {
            let cases: Vec<_> = task.findings.iter().filter(|finding| finding.contract == contract).collect();
            let transports: BTreeSet<_> = cases.iter().map(|finding| finding.result.response).collect();
            let drivers: BTreeSet<_> = cases
                .iter()
                .map(|finding| {
                    Path::new(&finding.result.command[0]).file_name().unwrap().to_string_lossy().into_owned()
                })
                .collect();
            assert_eq!(transports, BTreeSet::from([false, true]), "{contract}");
            assert_eq!(drivers, BTreeSet::from(["bald".to_owned(), "bald-elf".to_owned()]), "{contract}");
        }
        assert!(!task.findings.iter().any(|finding| finding.contract == "no-crash-or-timeout"));
    }
}
