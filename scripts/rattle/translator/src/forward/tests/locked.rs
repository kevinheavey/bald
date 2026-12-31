//! Run a registry package's own tests as a second check on the Rust
//! transformation. Cargo paths override only the staged packages. Refuse
//! to count a comparison if Cargo silently picks up a registry copy.
use super::*;
use crate::graph::TARGET;

fn run(cmd: &mut Command) -> Result<String> {
    let out = cmd.output()?;
    ensure!(
        out.status.success(),
        "failed {cmd:?}\n{}\n{}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    Ok(String::from_utf8(out.stdout)?)
}

fn release(p: &Package) -> Result<(&str, &str)> {
    ensure!(p.external && p.package_id.starts_with("registry+"), "expected a registry fixture");
    p.package_id.rsplit_once('#').and_then(|(_, id)| id.rsplit_once('@')).context("missing release")
}

fn verify(observed: &mut Value, graph: &Graph, order: &[String], root: &Path, staged: bool) -> Result<()> {
    let units = observed["units"].as_array_mut().context("missing Cargo units")?;
    for key in order {
        let p = &graph[key];
        let (name, version) = release(p)?;
        let id = ident(key);
        let mut found = units.iter_mut().filter(|u| u["target"]["name"] == id);
        let unit = found.next().context("missing comparison dependency")?;
        ensure!(found.next().is_none(), "ambiguous comparison dependency {name}");
        let src = if staged { root.join(&id).join("src") } else { p.src.clone() };
        let actual = Path::new(unit["target"]["src_path"].as_str().context("missing Cargo source path")?);
        ensure!(actual.canonicalize()? == src.join("lib.rs").canonicalize()?, "wrong {name} source");
        // Cargo abbreviates a path package ID to #version when its
        // directory has the package's name. Its manifest was copied
        // verbatim and its selected source was checked above.
        let selection = unit["pkg_id"].as_str().context("missing selected package")?;
        let exact = selection.ends_with(&format!("#{name}@{version}"));
        let abbreviated = selection.starts_with("path+")
            && src.parent().and_then(Path::file_name).is_some_and(|n| n == name)
            && selection.ends_with(&format!("#{version}"));
        ensure!(
            (exact || abbreviated) && unit["features"] == json!(p.features),
            "wrong release or features of {name}: {} / {}",
            unit["pkg_id"],
            unit["features"]
        );
        // Erase only the paths checked above. Compare all edges,
        // profiles, target kinds and the untouched development units.
        unit["pkg_id"] = json!(p.package_id);
        unit["target"]["src_path"] = json!(p.src.join("lib.rs"));
    }
    Ok(())
}

pub(super) fn compare(root: &Path, graph: &Graph, order: &[String], key: &str) -> Result<()> {
    let p = &graph[key];
    let source = p.src.parent().context("missing root manifest")?;
    let overlay = root.join(ident(key));
    let mut features = p.features.clone();
    let mut paths = Vec::new();
    for name in order {
        let unit = &graph[name];
        let package = root.join(ident(name));
        fs::copy(unit.src.parent().unwrap().join("Cargo.toml"), package.join("Cargo.toml"))?;
        if name != key {
            paths.push(package);
            if p.deps.contains(name) {
                let (dependency, _) = release(unit)?;
                features.extend(unit.features.iter().map(|f| format!("{dependency}/{f}")));
            }
        }
    }
    let lock = source.join("Cargo.lock");
    let locked = fs::read(&lock)?;
    fs::write(overlay.join("Cargo.lock"), &locked)?;
    let support_src = root.join("rt_dispatch.rs");
    let support_lib = root.join("librt_dispatch.rlib");
    fs::write(&support_src, support(true))?;
    run(Command::new("rustc")
        .args(["--edition=2024", "--crate-type=rlib", "--crate-name", NAME, "-O", "--target", TARGET])
        .arg(&support_src)
        .arg("-o")
        .arg(&support_lib))?;

    let mut baseline = None;
    let mut results = None;
    for staged in [false, true] {
        let dir = if staged { &overlay } else { source };
        let out = root.join(if staged { "after" } else { "before" });
        let cargo = || {
            let mut c = Command::new("cargo");
            c.current_dir(dir)
                .args(["test", "--offline", "--locked", "--lib", "--release", "--no-default-features", "-j1"])
                .args(["--target", TARGET, "--features", &features.join(","), "--target-dir"])
                .arg(&out)
                .env("CARGO_INCREMENTAL", "0");
            if staged {
                c.arg("--config").arg(format!("paths={}", json!(paths))).env(
                    "CARGO_ENCODED_RUSTFLAGS",
                    format!("--extern\x1f{NAME}={}\x1f-L\x1fdependency={}", support_lib.display(), root.display()),
                );
            }
            c
        };
        let mut units: Value = serde_json::from_str(&run(cargo().env("RUSTC_BOOTSTRAP", "1").args([
            "-Z",
            "unstable-options",
            "--unit-graph",
        ]))?)?;
        verify(&mut units, graph, order, root, staged)?;
        if let Some(other) = baseline.replace(units.clone()) {
            ensure!(other == units, "locked development graph changed");
        }
        let output = run(cargo().args(["--no-run", "--message-format=json-render-diagnostics"]))?;
        let mut executables = Vec::new();
        for line in output.lines() {
            let value: Value = serde_json::from_str(line)?;
            if value["reason"] == "compiler-artifact"
                && value["profile"]["test"] == true
                && let Some(path) = value["executable"].as_str()
            {
                executables.push(PathBuf::from(path));
            }
        }
        let [exe] = executables.as_slice() else { bail!("missing or ambiguous test executable") };
        ensure!(exe.canonicalize()?.starts_with(out.canonicalize()?), "test executable outside temporary target");
        for _ in 0..2 {
            let text = run(Command::new(exe).current_dir(dir).args(["--test-threads=1", "--color", "never"]))?;
            ensure!(text.contains("test result: ok.") && text.contains(" ... ok"), "empty or failed test harness");
            let statuses = text
                .lines()
                .filter(|l| l.starts_with("test ") && !l.starts_with("test result:"))
                .map(str::to_owned)
                .collect::<Vec<_>>();
            if let Some(before) = results.replace(statuses.clone()) {
                ensure!(before == statuses, "test names or statuses changed");
            }
            println!("staged={staged} {}", text.lines().find(|l| l.starts_with("test result:")).unwrap());
        }
        ensure!(fs::read(dir.join("Cargo.lock"))? == locked, "locked fixture changed");
    }
    Ok(())
}
