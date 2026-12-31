//! Regression fixture only. All selection logic is in the generic reducer.
use super::*;

#[test]
#[ignore = "requires the locked Bald dependencies in the Cargo cache"]
fn scoped_handles() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let app = root.join("consumer");
    fs::create_dir_all(app.join("src"))?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let flags = ["--bin".into(), "bald".into()];
    let units = expected(repo, "bald", &flags)?;
    let dep = Path::new(units["crossbeam_utils"]["source"].as_str().unwrap()).parent().unwrap().parent().unwrap();
    let copy = root.join("support");
    crate::emit::copy(dep, &copy)?;
    let src = copy.join("src");
    fs::write(
        app.join("Cargo.toml"),
        r#"
[package]
name = "consumer"
version = "1.0.0"
edition = "2024"
[workspace]
[dependencies]
crossbeam-utils = { path = "../support" }
libc = { version = "0.2", optional = true }
[features]
native = ["dep:libc"]
bound = []
"#,
    )?;
    let main = app.join("src/main.rs");
    let fixture = fs::read_to_string(repo.join("scripts/rattle/translator/fixtures/reach/scoped.rs"))?;
    fs::write(&main, &fixture)?;
    let cargo = |args: &[&str]| -> Result<()> {
        let out = Command::new("cargo").current_dir(&app).arg("--offline").args(args).output()?;
        ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        Ok(())
    };
    cargo(&["generate-lockfile"])?;
    let run = ["run", "--locked", "--quiet", "--target", graph::TARGET];
    let native = [&run[..], &["--features", "native"]].concat();
    let escape = "fn main(){let _ = crossbeam_utils::thread::scope(|s| s.spawn(|_| 1));}";
    let check_lifetime = || -> Result<()> {
        fs::write(&main, escape)?;
        let err = cargo(&run).unwrap_err();
        assert!(err.to_string().contains("lifetime may not live long enough"), "{err}");
        fs::write(&main, &fixture)?;
        Ok(())
    };
    cargo(&run)?;
    cargo(&native)?;
    check_lifetime()?;
    fs::write(
        &main,
        r#"use std::os::unix::thread::JoinHandleExt;
fn main() {
    crossbeam_utils::thread::scope(|s| {
        let child = s.spawn(|_| ());
        let _ = child.into_pthread_t();
        child.join().unwrap();
    }).unwrap();
}"#,
    )?;
    let err = cargo(&native).unwrap_err();
    assert!(err.to_string().contains("use of moved value"), "{err}");
    fs::write(&main, &fixture)?;

    let wrapper = root.join("driver");
    build_wrapper(&wrapper)?;
    // Compare the same impl indices and expanded obligations that the
    // application projection records for every selected dependency.
    let watched = ["crossbeam_utils".into()];
    let record = |dir: &Path, flags: &[String]| trace_for(&app, &wrapper, dir, "consumer", flags, &watched);
    let capture = |name: &str, flags: &[String]| -> Result<Vec<Cut>> {
        let dir = root.join(name);
        record(&dir, flags)?;
        let data = read(&dir, &watched)?;
        plan(&src, &data["crossbeam_utils"])
    };
    let active = capture("active", &["--features=native".into()])?;
    let platform = |c: &Cut| c.path.ends_with("thread.rs") && c.reason == "private Unix extension implementations";
    assert!(!active.iter().any(platform), "{active:?}");
    assert!(!active.iter().any(|c| c.reason == UNWIND), "{active:?}");
    // There need not be a call to either method for the impl to be required.
    let flags = ["--features=bound".into()];
    let proposed = capture("bound", &flags)?;
    assert!(proposed.iter().any(platform));
    let invalid = root.join("invalid");
    overlay(&invalid, &proposed)?;
    let err = record(&invalid, &flags).unwrap_err();
    assert!(err.to_string().contains("JoinHandleExt"), "{err}");

    let cuts = capture("original", &[])?;
    assert!(!cuts.iter().any(|c| c.reason == UNWIND), "{cuts:?}");
    let extension = cuts.iter().find(|c| platform(c)).context("missing platform candidate")?;
    assert_eq!(extension.owners.len(), 2);
    for method in ["::as_pthread_t", "::into_pthread_t"] {
        assert!(extension.owners.iter().any(|owner| owner.ends_with(method)));
    }

    let reduced = root.join("reduced");
    overlay(&reduced, &cuts)?;
    record(&reduced, &[])?;
    compare(&root.join("original"), &reduced, &cuts)?;
    // This isolated client deliberately tests both sides of the API boundary.
    for cut in &cuts {
        fs::copy(reduced.join("overlay").join(cut.path.canonicalize()?.strip_prefix("/")?), &cut.path)?;
    }
    cargo(&run)?;
    let err = cargo(&native).unwrap_err();
    for method in ["as_pthread_t", "into_pthread_t"] {
        assert!(err.to_string().contains(&format!("no method named `{method}`")), "{err}");
    }
    check_lifetime()
}

#[test]
#[ignore = "requires locked Crossbeam, Rattle and the cached standard library"]
fn atomic_dispatch() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let app = root.join("app");
    let dep = root.join("support");
    fs::create_dir_all(app.join("src"))?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let units = expected(repo, "bald", &["--bin".into(), "bald".into()])?;
    let original = Path::new(units["crossbeam_utils"]["source"].as_str().unwrap()).parent().unwrap().parent().unwrap();
    crate::emit::copy(original, &dep)?;
    fs::write(
        app.join("Cargo.toml"),
        r#"[package]
name = "consumer"
version = "1.0.0"
edition = "2024"
[workspace]
[dependencies]
crossbeam-utils = { path = "../support" }
"#,
    )?;
    let main = app.join("src/main.rs");
    fs::copy(repo.join("scripts/rattle/translator/fixtures/reach/dispatch.rs"), &main)?;
    let cargo = |args: &[&str]| -> Result<_> {
        let out = Command::new("cargo").current_dir(&app).arg("--offline").args(args).output()?;
        ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        Ok(out.stdout)
    };
    cargo(&["generate-lockfile"])?;
    let run = ["run", "--release", "--target", graph::TARGET, "--locked", "--", "panic"];
    let reference = cargo(&run)?;
    assert_eq!(reference, b"published 42, dropped 40003\n");
    let wrapper = root.join("driver");
    build_wrapper(&wrapper)?;
    let flags = ["--bin".into(), "consumer".into()];
    let before = root.join("before");
    let after = root.join("after");
    let reports = root.join("reports");
    let capture = |dir: &Path| trace_for(&app, &wrapper, dir, "consumer", &flags, &["crossbeam_utils".into()]);
    capture(&before)?;
    let result = evaluate(&app, "consumer", &["crossbeam_utils".into()], &flags, (&before, &after), &reports, capture);
    let report: Value = serde_json::from_slice(&fs::read(reports.join("report.json"))?)?;
    let library = &report["libraries"]["crossbeam_utils"];
    println!("layout {} refusal {}", library["layout"], library["layout_refusal"]);
    result?;
    assert_eq!(library["layout_validated"], true);
    assert!(library["layout"]["binding"].as_str().unwrap().contains("AtomicU64"));
    let (workspace, _) = crate::staging::workspace()?;
    let label = report["labels"]["crossbeam_utils"].as_str().unwrap();
    let staged = workspace.join(label.trim_start_matches("//")).join("src");
    // A second load type in the original client must veto specialization
    // before any marker bounds are introduced, even at the same byte size.
    let single = fs::read_to_string(&main)?;
    fs::write(&main, single.replace("fn main() {", "fn main() { let _ = AtomicCell::new([0u8; 8]).load();"))?;
    let mixed = root.join("mixed");
    capture(&mixed)?;
    let mixed_reports = root.join("mixed-reports");
    let blocked = evaluate(
        &app,
        "consumer",
        &["crossbeam_utils".into()],
        &flags,
        (&mixed, &root.join("mixed-after")),
        &mixed_reports,
        capture,
    );
    let checked: Value = serde_json::from_slice(&fs::read(mixed_reports.join("report.json"))?)?;
    let result = &checked["libraries"]["crossbeam_utils"];
    assert_eq!(result["layout_refusal"], "multiple concrete load types", "{blocked:?}");
    assert!(result.get("layout").is_none());
    fs::write(&main, single)?;
    fs::rename(dep.join("src"), root.join("untouched"))?;
    crate::emit::copy(&staged, &dep.join("src"))?;
    cargo(&["clean", "--target", graph::TARGET, "--release", "-p", "crossbeam-utils"])?;
    assert_eq!(cargo(&run)?, reference);
    fs::write(main, "fn main(){let _=crossbeam_utils::atomic::AtomicCell::new([0u8;8]).load();}")?;
    let error = cargo(&run).unwrap_err().to_string();
    assert!(error.contains("Admitted"), "{error}");
    Ok(())
}

#[test]
#[ignore = "requires locked Crossbeam, Rattle and the cached standard library"]
fn epoch_layout() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let app = root.join("app");
    fs::create_dir_all(app.join("src"))?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let units = expected(repo, "bald", &["--bin".into(), "bald".into()])?;
    let targets: [String; 2] = ["crossbeam_utils".into(), "crossbeam_epoch".into()];
    for n in &targets {
        let path = Path::new(units[n]["source"].as_str().unwrap()).parent().unwrap().parent().unwrap();
        crate::emit::copy(path, &root.join(n))?;
    }
    fs::write(
        app.join("Cargo.toml"),
        r#"[package]
name="consumer"
edition="2024"
version="1.0.0"
[workspace]
[dependencies]
crossbeam-utils={path="../crossbeam_utils"}
crossbeam-epoch={path="../crossbeam_epoch",default-features=false,features=["std"]}
[patch.crates-io]
crossbeam-utils={path="../crossbeam_utils"}
"#,
    )?;
    let main = app.join("src/main.rs");
    fs::copy(repo.join("scripts/rattle/translator/fixtures/reach/epoch.rs"), &main)?;
    let cargo = |args: &[&str]| -> Result<Vec<u8>> {
        let result = Command::new("cargo").current_dir(&app).arg("--offline").args(args).output()?;
        ensure!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        Ok(result.stdout)
    };
    cargo(&["generate-lockfile"])?;
    let run = ["run", "--release", "--locked", "--target", graph::TARGET];
    let reference = cargo(&run)?;
    assert_eq!(reference, b"tags 0 42 63 17, dropped 3\n");
    let wrapper = root.join("driver");
    build_wrapper(&wrapper)?;
    let flags = ["--bin".into(), "consumer".into()];
    let before = root.join("original");
    let after = root.join("reduced");
    let reports = root.join("reports");
    let capture = |dir: &Path| trace_for(&app, &wrapper, dir, "consumer", &flags, &targets);
    capture(&before)?;
    let outcome = evaluate(&app, "consumer", &targets, &flags, (&before, &after), &reports, capture);
    let report: Value = serde_json::from_slice(&fs::read(reports.join("report.json"))?)?;
    let lib = &report["libraries"]["crossbeam_epoch"];
    for c in lib["candidates"].as_array().unwrap() {
        println!("candidate {} {} {}", c["source"], c["reason"], c["start"]);
    }
    println!("epoch {} {} {} {:?}", lib["decision"], lib["layout"], lib["layout_refusal"], lib["diagnostic"]);
    outcome?;
    assert_eq!(lib["layout_validated"], true);
    assert_eq!(lib["layout"]["intrinsic"], "align_of");
    assert_eq!(lib["layout"]["reads"], 1);
    assert!(report["comparison"]["renumbered_bodies"].as_u64().unwrap() > 0);
    assert!(lib["transformations"].as_array().unwrap().iter().any(|v| v["rule"] == "qualified static trait call"));
    let (workspace, _) = crate::staging::workspace()?;
    for n in &targets {
        let src = root.join(n).join("src");
        fs::rename(&src, root.join(format!("saved-{n}")))?;
        let label = report["labels"][n].as_str().unwrap();
        crate::emit::copy(&workspace.join(label.trim_start_matches("//")).join("src"), &src)?;
    }
    cargo(&["clean", "--release", "--target", graph::TARGET])?;
    assert_eq!(cargo(&run)?, reference);
    Ok(())
}
