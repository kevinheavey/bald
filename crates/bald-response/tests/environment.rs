#![cfg(unix)]
use bald_response::Arguments;
use std::os::unix::process::CommandExt;
use std::process::Command;

#[test]
fn child_dump() {
    if std::env::var_os("BALD_RESPONSE_ENV_CHILD").is_none() {
        return;
    }
    let arguments = Arguments::load().unwrap();
    let actual: Vec<_> = arguments.iter().collect();
    let bytes = actual.iter().flat_map(|arg| arg.bytes().chain([0])).collect();
    let restored = Arguments::from_expanded(arguments.program().map(ToOwned::to_owned), bytes).unwrap();
    assert_eq!(restored.iter().collect::<Vec<_>>(), actual, "handoff must not reinject LINK");
    println!("EXPANDED={actual:?}");
}

#[test]
fn environment_and_nested_responses_preserve_literal_argv_order() {
    let dir = std::env::temp_dir().join(format!("bald-env-rsp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let inner = dir.join("inner space.rsp");
    let outer = dir.join("outer space.rsp");
    std::fs::write(&inner, "\"literal value\" \"\" \"apostrophe's\"").unwrap();
    std::fs::write(&outer, format!("\"@{}\" /stack:0x100000", inner.display())).unwrap();
    let output = Command::new(std::env::current_exe().unwrap())
        .arg0("lld-link")
        .args(["--exact", "child_dump", "--nocapture"])
        .env("BALD_RESPONSE_ENV_CHILD", "1")
        .env("LINK", format!("/out:\"early name.dll\" \"@{}\"", outer.display()))
        .env("_LINK_", "/out:\"late name.dll\" /stack:0x300000")
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    // link.exe's order: LINK, the command line, then _LINK_ (LLD #220973).
    let expected = [
        "/out:early name.dll",
        "literal value",
        "",
        "apostrophe's",
        "/stack:0x100000",
        "--exact",
        "child_dump",
        "--nocapture",
        "/out:late name.dll",
        "/stack:0x300000",
    ];
    assert!(String::from_utf8_lossy(&output.stdout).contains(&format!("EXPANDED={expected:?}")));
}

#[test]
fn automatic_msvc_response_files_use_windows_quoting_in_any_order() {
    let dir = std::env::temp_dir().join(format!("bald-auto-rsp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let first = dir.join("first.rsp");
    let second = dir.join("second.rsp");
    std::fs::write(&first, "main.obj /entry:main").unwrap();
    std::fs::write(&second, r#""/out:x\\y.exe" /subsystem:console"#).unwrap();
    let output = Command::new(std::env::current_exe().unwrap())
        .arg0("bald")
        .args(["--exact", "child_dump", "--nocapture"])
        .arg(format!("@{}", first.display()))
        .arg(format!("@{}", second.display()))
        .env("BALD_RESPONSE_ENV_CHILD", "1")
        .env_remove("LINK")
        .env_remove("_LINK_")
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    // Without LINK defaults, the later file's /out: still selects lld-link's
    // Windows quoting for both files, which keeps both backslashes.
    let expected =
        ["--exact", "child_dump", "--nocapture", "main.obj", "/entry:main", r"/out:x\\y.exe", "/subsystem:console"];
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains(&format!("EXPANDED={expected:?}")), "{stdout}");
}
