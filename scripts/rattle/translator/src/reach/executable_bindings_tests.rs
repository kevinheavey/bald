//! Check a direct scalar import in a real Cargo binary. Its dependency
//! also publicly exposes the same C provider. Use the release's locked
//! libc version and features, without hand-writing any ABI declarations.
use super::*;

#[test]
#[ignore = "requires the release libc package, x86-64 GNU/Linux, Rattle and Bazel"]
fn executable_receives_the_projected_platform_interface() -> Result<()> {
    const NAME: &str = "process_root";
    let tmp = tempfile::tempdir()?;
    let app = tmp.path().join("app");
    let scratch = tmp.path().join("capture");
    let target = tmp.path().join("target");
    let output = tmp.path().join("output");
    fs::create_dir_all(app.join("src"))?;
    fs::create_dir_all(app.join("platform/src"))?;
    fs::create_dir(&scratch)?;
    fs::write(
        app.join("Cargo.toml"),
        r#"
[workspace]
resolver = "3"
members = ["platform"]
[workspace.dependencies]
libc = { version = "=0.2.189", features = ["extra_traits"] }

[package]
name = "process_root"
edition = "2024"
version = "0.0.0"
[dependencies]
platform = { path = "platform" }
libc.workspace = true
"#,
    )?;
    fs::write(
        app.join("platform/Cargo.toml"),
        r#"
[package]
name = "platform"
edition = "2024"
version = "0.0.0"
[dependencies]
libc.workspace = true
"#,
    )?;
    fs::write(
        app.join("platform/src/lib.rs"),
        r#"
pub use libc as os;
pub fn pid() -> i32 { unsafe { os::getpid() } }
"#,
    )?;
    fs::write(
        app.join("src/main.rs"),
        r#"
fn main() {
    let limit = libc::c_long::try_from(u64::MAX).unwrap_or(libc::c_long::MAX);
    assert_eq!(limit, i64::MAX);
    let pid = platform::pid();
    assert!(pid > 0);
    assert_eq!(pid, unsafe { platform::os::getpid() });
    println!("checked");
}
#[cfg(test)]
fn test_value() -> libc::c_long { -21 }
"#,
    )?;
    let cargo = |args: &[&str]| -> Result<()> {
        let out = Command::new("cargo")
            .current_dir(&app)
            .args(args)
            .env("CARGO_TARGET_DIR", &target)
            .env("CARGO_NET_OFFLINE", "true")
            .output()?;
        ensure!(out.status.success(), "Cargo reference failed: {}", String::from_utf8_lossy(&out.stderr));
        Ok(())
    };
    cargo(&["generate-lockfile"])?;
    cargo(&["build", "--locked", "--release", "--target", graph::TARGET, "--bin", NAME])?;
    let flags = ["--release".into(), "--bin".into(), NAME.into()];
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let original = expected(repo, "bald", &["--release".into(), "--bin".into(), "bald".into()])?;
    let selected = expected(&app, NAME, &flags)?;
    for field in ["package_id", "features", "original_sha256"] {
        assert_eq!(original["libc"][field], selected["libc"][field], "{field}");
    }
    check_target(&app, &scratch, NAME, &[], &flags, &output)?;
    let plan: Value = serde_json::from_slice(&fs::read(output.join("plan.json"))?)?;
    let units = &plan["packages"];
    let api = &units["libc"]["transformations"][0]["bindings"];
    let user = &api["consumers"][NAME];
    ensure!(user["checks"]["mir_sha256"].as_array().is_some_and(|a| a.len() == 2), "missing executable checks: {user}");
    assert!(user["uses"].as_array().unwrap().contains(&json!("c_long")));
    assert_eq!(user["checks"]["shared_modules"]["facades"], json!(["platform"]));
    assert_eq!(user["checks"]["shared_modules"]["via"], json!(["platform"]));
    assert_eq!(api["consumers"]["platform"]["provider_modules"]["application"], NAME);
    let changes = units[NAME]["transformations"].as_array().context("missing application changes")?;
    for rule in ["application binding re-export", "executable C bindings"] {
        assert_eq!(
            changes.iter().filter(|e| e["rule"] == rule && e["classification"] == "foreign").count(),
            1,
            "{rule}"
        );
    }
    let label = units[NAME]["label"].as_str().context("missing executable")?;
    let (workspace, _) = crate::staging::workspace()?;
    let build = Command::new("bazel").current_dir(&workspace).args(["build", "--jobs=1", label]).status()?;
    let binary = workspace.join("bazel-bin").join(label.trim_start_matches("//")).join(NAME);
    ensure!(
        build.success() && binary.with_extension("unproved").is_file() && !binary.with_extension("verdict").exists(),
        "missing unproved image"
    );
    for path in [target.join(graph::TARGET).join("release").join(NAME), binary] {
        let run = Command::new(&path).output()?;
        ensure!(
            run.status.success() && run.stdout == b"checked\n" && run.stderr.is_empty(),
            "unexpected result: {run:?}"
        );
    }
    Ok(())
}
