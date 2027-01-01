//! Link a minimal consumer with the actual release build script. Keep
//! the generated C archive, process link settings and selected Rust
//! dependencies tied to a single application capture.
use super::*;

fn symbols(binary: &Path, requested: &BTreeSet<String>) -> Result<BTreeSet<String>> {
    let output = Command::new("readelf").args(["-W", "--dyn-syms"]).arg(binary).output()?;
    ensure!(output.status.success() && output.stderr.is_empty());
    let table = String::from_utf8(output.stdout)?;
    let mut result = BTreeSet::new();
    for line in table.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if let [_, _, _, "FUNC", "GLOBAL", "DEFAULT", section, name] = fields.as_slice()
            && *section != "UND"
            && requested.contains(*name)
        {
            ensure!(result.insert((*name).to_string()), "duplicate dynamic symbol");
        }
    }
    Ok(result)
}

pub(super) fn images(root: &Path, startup: bool) -> Result<(PathBuf, PathBuf, Value)> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let app = root.join("app");
    let target = root.join("native");
    let scratch = root.join("capture");
    let output = root.join("output");
    fs::create_dir_all(app.join("src"))?;
    fs::create_dir(&scratch)?;
    fs::copy(repo.join("Cargo.lock"), app.join("Cargo.lock"))?;
    fs::copy(repo.join("crates/bald/build.rs"), app.join("build.rs"))?;
    let mut units = vec!["cty", "mold_mimalloc_sys"];
    let (fixture, extra) = if startup {
        fs::create_dir(app.join("src/allocator"))?;
        for file in ["src/allocator.rs", "src/allocator/initial.rs"] {
            fs::copy(repo.join("crates/bald").join(file), app.join(file))?;
        }
        units.extend(["bald_bumpalloc", "bald_env", "bald_memory_advice", "libc", "nix"]);
        let dependencies = format!(
            r#"
libc={{version="=0.2.189",features=["extra_traits"]}}
nix={{version="0.32",default-features=false,features=["event","feature","fs","poll","process","resource","sched","signal","time","uio","user","zerocopy"]}}
bald-memory-advice={{path={:?}}}
bald-bumpalloc={{path={:?}}}
bald-env={{path={:?}}}
"#,
            repo.join("crates/bald-memory-advice"),
            repo.join("crates/bald-bumpalloc"),
            repo.join("crates/bald-env")
        );
        ("allocator_startup.rs", dependencies)
    } else {
        ("allocator_exports.rs", String::new())
    };
    let manifest = format!(
        r#"
[workspace]
resolver="3"
[package]
name="bald"
version="0.0.0"
edition="2024"
[profile.release]
lto="thin"
codegen-units=1
debug="line-tables-only"

[dependencies]
mold-mimalloc-sys={{version="=0.1.49",features=["override","v2","extended"]}}
{extra}
[build-dependencies]
bald-build-runtime={{path={:?}}}
bald-lto-build-lib={{path={:?}}}
"#,
        repo.join("crates/bald-build-runtime"),
        repo.join("crates/bald-lto-build-lib")
    );
    fs::write(app.join("Cargo.toml"), manifest)?;
    fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/reach").join(fixture), app.join("src/main.rs"))?;
    let cargo = |args: &[&str]| -> Result<()> {
        let result = Command::new("cargo")
            .current_dir(&app)
            .args(args)
            .env("CARGO_TARGET_DIR", &target)
            .env("CARGO_NET_OFFLINE", "true")
            .output()?;
        ensure!(result.status.success(), "Cargo reference failed: {}", String::from_utf8_lossy(&result.stderr));
        Ok(())
    };
    cargo(&["metadata", "--format-version", "1", "--filter-platform", graph::TARGET])?;
    let flags = ["--release".into(), "--bin".into(), "bald".into()];
    let release = expected(repo, "bald", &flags)?;
    let selected = expected(&app, "bald", &flags)?;
    for key in units {
        for field in ["package_id", "features", "profile", "original_sha256"] {
            assert_eq!(selected[key][field], release[key][field], "{key} {field}");
        }
    }
    cargo(&["build", "--locked", "--release", "--target", graph::TARGET, "--bin", "bald", "-j2"])?;
    check_target(&app, &scratch, "bald", &[], &flags, &output)?;
    let read = |name: &str| -> Result<Value> { Ok(serde_json::from_slice(&fs::read(output.join(name))?)?) };
    let plan = read("plan.json")?;
    let evidence = read("report.json")?;
    assert_eq!(evidence["validated"], true);
    let binary = &plan["packages"]["bald"];
    let label = binary["label"].as_str().context("missing application")?;
    let options = &evidence["expected_units"]["bald"]["build_inputs"]["binary_link"];
    assert_eq!(*options, binary["build_script"]["binary_link"]);
    let link = binary["transformations"]
        .as_array()
        .context("missing program adaptations")?
        .iter()
        .find(|item| item["rule"] == "executable link options")
        .context("missing linker flags")?;
    assert_eq!(*options, link["options"]);
    let args: Vec<String> = serde_json::from_value(options["arguments"].clone())?;
    let requested = args
        .iter()
        .filter_map(|s| s.strip_prefix("-Wl,--export-dynamic-symbol="))
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    assert_eq!(requested.len(), 20);
    let (workspace, _) = crate::staging::workspace()?;
    let build = Command::new("bazel").current_dir(&workspace).args(["build", "--jobs=1", label]).status()?;
    let exe = workspace.join("bazel-bin").join(label.trim_start_matches("//")).join("bald");
    ensure!(
        build.success() && exe.with_extension("unproved").is_file() && !exe.with_extension("verdict").exists(),
        "wrong native executable status"
    );
    let reference = target.join(graph::TARGET).join("release/bald");
    let defined = symbols(&reference, &requested)?;
    ensure!(["malloc", "calloc", "realloc", "free", "aligned_alloc"].iter().all(|n| defined.contains(*n)));
    assert_eq!(symbols(&exe, &requested)?, defined);
    Ok((reference, exe, binary.clone()))
}

#[test]
#[ignore = "requires the locked build dependencies, x86-64 GNU/Linux, Rattle and Bazel"]
fn preserve_the_linkers_allocator_exports() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (reference, exe, _) = images(tmp.path(), false)?;
    for file in [&reference, &exe] {
        let result = Command::new(file).output()?;
        ensure!(
            result.status.success() && result.stdout == b"host 20302\n" && result.stderr.is_empty(),
            "unexpected allocator result: {result:?}"
        );
    }
    Ok(())
}
