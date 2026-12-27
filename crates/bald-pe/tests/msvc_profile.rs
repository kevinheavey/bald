//! Check the backend contract locally without requiring a Visual Studio install.
#![cfg(unix)]
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

#[test]
fn explicit_profile_backend_gets_the_expanded_command_and_owns_the_image() {
    let dir = tempfile::tempdir().unwrap();
    let tool = dir.path().join("Microsoft LINK");
    fs::write(
        &tool,
        r#"#!/bin/sh
test -z "$LINK$_LINK_" || exit 2
printf '%s\n' "$@" > received
case "$*" in
*/USEPROFILE*) exit 1;;
esac
echo image > app.exe
"#,
    )
    .unwrap();
    fs::set_permissions(&tool, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |mode| {
        fs::write(
            dir.path().join("input.rsp"),
            format!(r#"/LTCG {mode} "/PGD:Training Data.PGD" /OUT:app.exe main.obj"#),
        )
        .unwrap();
        Command::new(env!("CARGO_BIN_EXE_bald-pe"))
            .current_dir(dir.path())
            .args(["--flavor", "lld-link"])
            .arg(format!("--msvc-ltcg={}", tool.display()))
            .arg("@input.rsp")
            .env("LINK", "/NOLOGO")
            .env("_LINK_", "/NOLOGO")
            .output()
            .unwrap()
    };
    let result = run("/GENPROFILE");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(
        fs::read_to_string(dir.path().join("received")).unwrap(),
        "/NOLOGO\n/LTCG\n/GENPROFILE\n/PGD:Training Data.PGD\n/OUT:app.exe\nmain.obj\n/NOLOGO\n"
    );
    assert_eq!(fs::read(dir.path().join("app.exe")).unwrap(), b"image\n");
    let failed = run("/USEPROFILE");
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("profile-guided MSVC link failed"));
}
