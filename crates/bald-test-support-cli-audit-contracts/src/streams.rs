//! Output switches for the wrong object format are rejected, and streaming
//! an image keeps standard output for its bytes.

use std::path::Path;

use bald_test_support_cli_audit_oracle::drivers::binary;
use bald_test_support_cli_audit_oracle::repr::py_list;
use bald_test_support_cli_audit_oracle::text::contains;
use bald_test_support_cli_audit_runner::{Args, FRONTENDS, SENTINEL, Task, read_bytes, transport, write};

use crate::magic;

const FOREIGN: [(&[&str], &[u8]); 6] = [
    (&["--dll"], b"--dll requires PE/COFF inputs"),
    (&["/dll"], b"/dll requires PE/COFF inputs"),
    (&["-dylib"], b"-dylib requires Mach-O inputs"),
    (&["-bundle"], b"-bundle requires Mach-O inputs"),
    (&["-execute"], b"-execute requires Mach-O inputs"),
    (&["-arch", "x86_64"], b"Mach"),
];

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    let out = root.join("format-conflict");
    // Exercise the default grammar, where these switches are recognized
    // before the object determines the format.
    if driver.name == "native-elf" {
        for (frontend, package) in [("universal", "bald"), ("standalone", "bald-elf")] {
            let program = binary(&task.audit.directory, package);
            for response in [false, true] {
                for (flags, diagnostic) in FOREIGN {
                    write(&out, SENTINEL);
                    let command = Args::default()
                        .arg(&program)
                        .arg("--no-fork")
                        .args(flags)
                        .args(&driver.flags)
                        .arg(obj)
                        .arg("-o")
                        .arg(&out);
                    let p = task.invoke(command, root, response);
                    let case = format!("{}/{frontend}/{}", py_list(flags), transport(response));
                    task.health(&case, &p);
                    task.check(
                        p.failed() && contains(&p.stderr, diagnostic) && read_bytes(&out).as_deref() == Some(SENTINEL),
                        "reject-foreign-output-option",
                        &case,
                        &p,
                        "",
                    );
                }
            }
        }
    }
    let destination: &[&str] = if driver.name == "coff" { &["/out:-"] } else { &["-o", "-"] };
    let candidates: &[&[&str]] = match driver.name {
        "macho" => &[&["-t"], &["-map", "-"]],
        "coff" => &[&["/lldmap:-"]],
        "mingw" => &[&["--Map=-"], &["--dependency-file=-"]],
        _ => &[&["--print-map"], &["--Map=-"]],
    };
    for (frontend, response) in FRONTENDS {
        let command = task.bald(frontend, false).args(&driver.flags).arg(obj).args(destination);
        let case = format!("{frontend}/{}", transport(response));
        let p = task.invoke(command.clone().arg("--stats"), root, response);
        task.health(&case, &p);
        task.check(
            p.ok() && p.stdout.starts_with(magic(driver.name)),
            "stream-output-starts-with-image",
            &case,
            &p,
            "",
        );
        for flags in candidates {
            let p = task.invoke(command.clone().args(*flags), root, response);
            let description = format!("{}/{case}", py_list(flags));
            task.health(&description, &p);
            task.check(
                p.failed() && p.stdout.is_empty() && contains(&p.stderr, b"text reports to standard output"),
                "stream-output-rejects-text-report",
                &description,
                &p,
                "",
            );
        }
    }
    Ok(())
}
