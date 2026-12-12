//! Advisory compatibility controls intentionally ignore their operands. A
//! flag-looking value must neither change the driver nor hide the link
//! behind a successful help or version response.

use std::path::Path;

use bald_test_support_cli_audit_oracle::drivers::is_gnu;
use bald_test_support_cli_audit_runner::{Args, FRONTENDS, SENTINEL, Task, read_bytes, transport, write};

const OPTIONS: [&str; 8] = [
    "--thread-count-initial",
    "--thread-count-middle",
    "--thread-count-final",
    "--icf-iterations",
    "--hash-bucket-empty-fraction",
    "--rosegment-gap",
    "--build-id-chunk-size-for-treehash",
    "--build-id-min-file-size-for-treehash",
];

const VALUES: [&str; 8] =
    ["--personality=invalid", "--chroot=missing-root", "-mwasm32", "-mi386pep", "-arch", "--help", "--version", "--"];

/// Whether `run` does anything for the driver.
pub fn applies(driver: &str) -> bool {
    is_gnu(driver)
}

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    let output = root.join("literal-controls-output");
    let base = Args::default().args(&driver.flags).arg(obj).arg("-o").arg(&output);
    let baseline = task.invoke(task.bald("standalone", false).args(&base.0), root, false);
    if baseline.failed() {
        return Err(format!(
            "{} compatibility fixture failed: {}",
            driver.name,
            String::from_utf8_lossy(&baseline.stderr)
        ));
    }
    let expected = read_bytes(&output);
    for option in OPTIONS {
        for value in VALUES {
            for (frontend, response) in FRONTENDS {
                write(&output, SENTINEL);
                let command = task.bald(frontend, false).arg(option).arg(value).args(&base.0);
                let p = task.invoke(command, root, response);
                let case = format!("{option}={value}/{frontend}/{}", transport(response));
                task.health(&case, &p);
                task.check(
                    p.ok() && read_bytes(&output) == expected,
                    "literal-compatibility-operands-preserve-link",
                    &case,
                    &p,
                    "",
                );
            }
        }
    }
    Ok(())
}
