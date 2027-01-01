use super::*;

fn folder(root: &Path) -> Result<PathBuf> {
    let dir = root.join("out");
    fs::create_dir_all(&dir)?;
    fs::create_dir_all(root.join("run"))?;
    Ok(dir)
}

#[test]
fn reject_mixed_or_unrepresentable_directives() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = folder(tmp.path())?;
    let flag = "cargo:rustc-link-arg-bin=app=-no-pie";
    for other in [
        "cargo:rustc-link-arg-bin=app=-Wl,-z,now",
        "cargo::rustc-link-arg-bin=other=-Wl,-z,pack-relative-relocs",
        "cargo:rustc-link-arg-bin=app=-Wl,--export-dynamic-symbol=foo*",
        "cargo::rustc-link-arg-bin=app=-Wl,--export-dynamic-symbol=foo,-s",
        "cargo::rustc-link-arg-bin=app=-L/usr/lib",
        "cargo:rustc-link-lib=static=abc",
        "cargo::rustc-link-arg=-no-pie",
        "cargo::rustc-cfg=active",
        "cargo::rustc-env=FOO=bar",
        "cargo:rustc-link-arg-bin=app=-L$OUT_DIR/missing",
        "cargo:rustc-link-arg-bin=app=-no-pie",
        "cargo:::rustc-flags=-s",
        " cargo:rustc-link-arg-bin=app=-Wl,--export-dynamic-symbol=ok",
    ] {
        ensure!(read(&out, "app", &format!("{flag}\n{other}\n")).is_err(), "accepted {other}");
    }
    let log = format!("cargo::rustc-link-arg-bin=app=-Wl,--export-dynamic-symbol=okay_2\n{flag}\n");
    let plan = read(&out, "app", &log)?;
    assert_eq!(plan.report()["arguments"], json!(["-Wl,--export-dynamic-symbol=okay_2", "-no-pie"]));
    fs::write(tmp.path().join("run/stdout"), log)?;
    assert_eq!(plan.checked_report()?, plan.report());
    fs::write(tmp.path().join("run/stdout"), flag)?;
    assert!(plan.checked_report().is_err());
    Ok(())
}

#[test]
fn reject_different_archive_selectors_and_compiler_inputs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = folder(tmp.path())?;
    let search = out.join("search");
    fs::create_dir(&search)?;
    let name = search.join("liba.a");
    let log = format!("cargo::rustc-link-arg-bin=sample=-L{}\n", search.display());
    for unexpected in ["INPUT(\"/other/libgcc_eh.a\")\n", "INPUT(libc.a)\n", "GROUP(libwrong.a)\n", ""] {
        fs::write(&name, unexpected)?;
        assert!(read(&out, "sample", &log).is_err());
    }
    fs::write(search.join("unrelated.a"), "")?;
    assert!(read(&out, "sample", &log).is_err());
    let artifact = tmp.path().join("libsample-xxxx.rmeta");
    let dep = tmp.path().join("sample-xxxx.d");
    let control = format!("{}: src/main.rs\n{}: src/main.rs\n", dep.display(), artifact.display());
    let message = json!({"filenames":[artifact]});
    for suffix in ["# env-dep:OUT_DIR=x", "# env-dep:OUT_DIR", out.to_str().unwrap()] {
        fs::write(&dep, format!("{control}{suffix}\n"))?;
        assert!(check_inputs(&message, &out).is_err());
    }
    fs::write(dep, control)?;
    check_inputs(&message, &out)?;
    Ok(())
}

const NAME: &str = "link_sample";
const SCRIPT: &str = r#"
fn main() {
    let dir=std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(dir.join("unconsumed"),dir.display().to_string()).unwrap();
    println!("cargo::rustc-link-arg-bin=link_sample=-Wl,--export-dynamic-symbol=main");
    println!("cargo:rustc-link-arg-bin=link_sample=-Wl,-z,pack-relative-relocs");
    if STATIC {
        let search=dir.join("choice");
        std::fs::create_dir_all(&search).unwrap();
        let probe=std::process::Command::new("cc").arg("-print-file-name=libgcc_eh.a").output().unwrap();
        let archive=String::from_utf8(probe.stdout).unwrap();
        std::fs::write(search.join("libgcc_s.a"),format!("INPUT(\"{}\")\n",archive.trim())).unwrap();
        println!("cargo::rustc-link-arg-bin=link_sample=-no-pie");
        println!("cargo::rustc-link-arg-bin=link_sample=-L{}",search.display());
    }
}
"#;

fn fixture(app: &Path, source: &str, fixed: bool) -> Result<()> {
    fs::create_dir_all(app.join("src"))?;
    fs::write(app.join("Cargo.toml"), "[package]\nname='link_sample'\nversion='1.0.0'\nedition='2024'\n[workspace]\n")?;
    fs::write(app.join("build.rs"), SCRIPT.replace("STATIC", &fixed.to_string()))?;
    fs::write(app.join("src/main.rs"), source)?;
    ensure!(Command::new("cargo").current_dir(app).args(["generate-lockfile", "--offline"]).status()?.success());
    Ok(())
}

fn capture_fixture(app: &Path, target: &Path) -> Result<Graph> {
    let flags = vec!["--release".into(), "--bin".into(), NAME.into()];
    let (mut g, _) = graph::resolve(app, &[NAME.into()], false, &flags)?;
    let messages = target.with_extension("jsonl");
    let status = Command::new("cargo")
        .current_dir(app)
        .env("CARGO_TARGET_DIR", target)
        .args(["check", "--offline", "--locked", "--message-format=json", "--target", TARGET])
        .args(&flags)
        .stdout(fs::File::create(&messages)?)
        .status()?;
    ensure!(status.success(), "cannot check link fixture");
    import(&mut g, fs::File::open(messages)?)?;
    Ok(g)
}

#[test]
fn require_cargo_dep_info_before_treating_output_as_link_only() -> Result<()> {
    for (src, accepted) in [
        ("fn main() {}", true),
        ("fn main(){println!(\"{}\",env!(\"OUT_DIR\"));}", false),
        ("fn main(){let _=option_env!(\"OUT_DIR\");}", false),
        ("fn main(){let _=include_str!(concat!(env!(\"OUT_DIR\"),\"/unconsumed\"));}", false),
    ] {
        let tmp = tempfile::tempdir()?;
        let app = tmp.path().join("app");
        fixture(&app, src, false)?;
        let a = capture_fixture(&app, &tmp.path().join("first"))?;
        let unit = &a[NAME];
        assert_eq!(unit.binary_link.is_some(), accepted, "{:?}", unit.blockers);
        assert!(unit.script.is_none());
        if accepted {
            let b = capture_fixture(&app, &tmp.path().join("second"))?;
            assert_eq!(build_inputs(unit)?, build_inputs(&b[NAME])?);
            let first = unit.binary_link.as_ref().unwrap();
            let second = b[NAME].binary_link.as_ref().unwrap();
            assert_ne!(crate::emit::hash(&first.dir)?, crate::emit::hash(&second.dir)?);
        } else {
            assert!(unit.blockers.iter().any(|s| s.contains("source uses OUT_DIR")));
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires the staged Rattle toolchain and Bazel"]
fn preserve_binary_options_through_the_final_foreign_image() -> Result<()> {
    for fixed in [false, true] {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let app = root.join("app");
        let target = root.join("native");
        fixture(&app, "fn main(){println!(\"served\");}", fixed)?;
        let g = capture_fixture(&app, &target)?;
        let options = g[NAME].binary_link.as_ref().with_context(|| format!("{:?}", g[NAME].blockers))?;
        let status = Command::new("cargo")
            .current_dir(&app)
            .env("CARGO_TARGET_DIR", &target)
            .args(["build", "--offline", "--locked", "--release", "--target", TARGET])
            .status()?;
        ensure!(status.success());
        let output = root.join("output");
        fs::create_dir(&output)?;
        crate::translate(
            g.clone(),
            g.keys().cloned().collect(),
            &output,
            crate::Translation {
                action: "probe".into(),
                roots: vec![NAME.into()],
                flags: vec!["--release".into(), "--bin".into(), NAME.into()],
                manual: Default::default(),
                driver: None,
                comparison: Default::default(),
                registry_test: false,
                application: None,
                exports: None,
            },
        )?;
        let plan: Value = serde_json::from_slice(&fs::read(output.join("plan.json"))?)?;
        let binary = &plan["packages"][NAME];
        assert_eq!(binary["transformations"][0]["options"], options.checked_report()?);
        let label = binary["label"].as_str().context("missing binary")?;
        let (workspace, _) = crate::staging::workspace()?;
        ensure!(Command::new("bazel").current_dir(&workspace).args(["build", "--jobs=1", label]).status()?.success());
        let exe = workspace.join("bazel-bin").join(label.trim_start_matches("//")).join(NAME);
        ensure!(exe.with_extension("unproved").is_file() && !exe.with_extension("verdict").exists());
        for file in [target.join(TARGET).join("release").join(NAME), exe] {
            let out = Command::new(&file).output()?;
            ensure!(out.status.success() && out.stdout == b"served\n" && out.stderr.is_empty(), "execution: {out:?}");
            let elf = Command::new("readelf").args(["-W", "-h", "-d", "--dyn-syms"]).arg(&file).output()?;
            ensure!(elf.status.success() && elf.stderr.is_empty());
            let dump = String::from_utf8(elf.stdout)?;
            let kind = if fixed { "EXEC" } else { "DYN" };
            ensure!(
                dump.lines().any(|l| l.trim_start().starts_with("Type:") && l.split_whitespace().nth(1) == Some(kind)),
                "wrong image type for {}",
                file.display()
            );
            ensure!(
                dump.lines().any(|l| l.contains("FUNC")
                    && l.contains("GLOBAL")
                    && !l.contains("UND")
                    && l.split_whitespace().last() == Some("main")),
                "missing main export from {}",
                file.display()
            );
            if fixed {
                ensure!(!dump.contains("[libgcc_s.so.1]"), "static unwinder not selected");
            } else {
                ensure!(
                    dump.contains("(RELR)") && dump.contains("(RELRSZ)") && dump.contains("(RELRENT)"),
                    "missing packed relocations"
                );
            }
        }
        if fixed {
            // A direct Bazel invocation must check the bytes again even
            // when the original Cargo scratch is gone. Never modify the
            // content-addressed package to simulate a stale archive.
            let package = crate::support::checked_package(&workspace, label, NAME)?;
            let temp = tempfile::Builder::new().prefix("archive_check_").tempdir_in(&workspace)?;
            let copy = temp.path();
            crate::emit::copy(&package.join("src"), &copy.join("src"))?;
            fs::copy(package.join("BUILD.bazel"), copy.join("BUILD.bazel"))?;
            let mut changed = fs::read(package.join("search-archive.bin"))?;
            assert!(!changed.is_empty());
            changed[0] ^= 1;
            fs::write(copy.join("search-archive.bin"), changed)?;
            let target = format!("//{}:checked_search", copy.file_name().unwrap().to_str().unwrap());
            let reject = Command::new("bazel").current_dir(&workspace).args(["build", "--jobs=1", &target]).output()?;
            let log = String::from_utf8_lossy(&reject.stderr);
            ensure!(
                !reject.status.success() && log.lines().any(|line| line == "native search archive checksum failed"),
                "stale archive check: {log}"
            );
            fs::write(options.dir.join("choice/libgcc_s.a"), "")?;
            assert!(options.checked_report().is_err());
        }
    }
    Ok(())
}
