//! A reproducer records the version the frontend's banner shows.

use std::path::Path;

use bald_test_support_cli_audit_oracle::repr::py_bytes;
use bald_test_support_cli_audit_oracle::tar::member;
use bald_test_support_cli_audit_oracle::text::version;

use bald_test_support_cli_audit_runner::Task;

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    for frontend in ["universal", "standalone"] {
        let cwd = root.join(format!("repro-version-{frontend}"));
        std::fs::create_dir(&cwd).map_err(|error| format!("{}: {error}", cwd.display()))?;
        let command = task.bald(frontend, false);
        let banner = task.invoke(command.clone().arg("--version"), &cwd, false);
        task.health(frontend, &banner);
        let found = version(&banner.stdout).map(<[u8]>::to_vec);
        task.check(banner.ok() && found.is_some(), "frontend-version-banner", frontend, &banner, "");
        let Some(found) = found else { continue };
        let flags: &[&str] = if task.driver.name == "coff" {
            &["/out:out", "/reproduce:link.tar"]
        } else {
            &["-o", "out", "--reproduce=link.tar"]
        };
        let result = task.invoke(command.args(&task.driver.flags).args(flags).arg(obj), &cwd, false);
        task.health(frontend, &result);
        let archived = std::fs::read(cwd.join("link.tar"))
            .map_err(|error| error.to_string())
            .and_then(|archive| member(&archive, "link/version.txt"));
        let archived = match archived {
            Ok(archived) => archived.trim_ascii().to_vec(),
            Err(error) => {
                task.check(false, "reproduction-version", frontend, &result, &error);
                continue;
            }
        };
        let expected = [&b"bald "[..], &found].concat();
        task.check(
            result.ok() && archived == expected,
            "reproduction-version",
            frontend,
            &result,
            &format!("banner version {}, archived {}", py_bytes(&found), py_bytes(&archived)),
        );
    }
    Ok(())
}
