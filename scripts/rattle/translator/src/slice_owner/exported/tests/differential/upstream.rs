//! Execute the provider's own unit tests with the application's normal
//! dependency. The upstream lock supplies the three dev edges only.
use super::*;

fn dev_edges(root: &Path, p: &Package, evidence: &Value) -> Result<Vec<String>> {
    let target = root.join("dev");
    let output = Command::new("cargo")
        .current_dir(p.src.parent().context("missing dependency manifest")?)
        .args(["test", "--locked", "--offline", "--no-run", "--release", "--lib", "--no-default-features"])
        .arg("--features")
        .arg(p.features.join(","))
        .args(["--target", TARGET, "--message-format=json-render-diagnostics", "-j2", "--target-dir"])
        .arg(&target)
        .output()?;
    ensure!(output.status.success(), "building upstream helpers: {}", String::from_utf8_lossy(&output.stderr));
    let mut search_paths = BTreeSet::new();
    let mut externs = BTreeMap::new();
    let deps = &evidence["supplemental_test_dependencies"];
    for line in std::str::from_utf8(&output.stdout)?.lines() {
        let msg: Value = serde_json::from_str(line)?;
        if msg["reason"] != "compiler-artifact" {
            continue;
        }
        let name = msg["target"]["name"].as_str().context("missing library name")?;
        if matches!(name, "bstr" | "memchr") {
            continue;
        }
        for entry in msg["filenames"].as_array().context("missing artifacts")? {
            let path = Path::new(entry.as_str().context("missing artifact")?);
            if !path.extension().is_some_and(|e| e == "rlib") {
                continue;
            }
            ensure!(path.canonicalize()?.starts_with(target.canonicalize()?.join(TARGET)), "unexpected dev artifact");
            search_paths.insert(format!("-L{}", search(path.parent().unwrap())));
            if p.dev_names.contains(name) {
                ensure!(
                    deps[name]["package_id"] == msg["package_id"] && deps[name]["features"] == msg["features"],
                    "changed test dependency {name}"
                );
                ensure!(
                    externs.insert(name.to_owned(), format!("--extern={name}={}", path.display())).is_none(),
                    "ambiguous test dependency {name}"
                );
            }
        }
    }
    ensure!(externs.keys().eq(p.dev_names.iter()) && externs.len() == 3, "unexpected dev edges");
    Ok(search_paths.into_iter().chain(externs.into_values()).collect())
}

fn run(root: &Path, p: &Package, src: &Path, args: &[String]) -> Result<BTreeSet<String>> {
    let exe = root.join("upstream");
    let mut rustc = Command::new("rustc");
    crate::resolve::configure_cargo(&mut rustc, p);
    checked(
        rustc
            .args(["--test", "--target", TARGET, "--edition", &p.edition, "-O", "--crate-name=bstr"])
            .args(args)
            .arg("--extern")
            .arg(format!("memchr={}", root.join("libmemchr.rlib").display()))
            .arg(src.join("lib.rs"))
            .arg("-o")
            .arg(&exe),
    )?;
    let out = Command::new(exe).args(["--test-threads=1", "--color=never", "--format=pretty"]).output()?;
    let stdout = std::str::from_utf8(&out.stdout)?;
    ensure!(out.status.success(), "upstream test failure: {stdout} {}", String::from_utf8_lossy(&out.stderr));
    let cases: BTreeSet<_> =
        stdout.lines().filter_map(|s| s.strip_prefix("test ")?.strip_suffix(" ... ok")).map(String::from).collect();
    ensure!(
        cases.len() == 40 && stdout.contains("40 passed; 0 failed; 0 ignored"),
        "unexpected upstream tests: {stdout}"
    );
    Ok(cases)
}

#[test]
#[ignore = "builds locked bstr test dependencies and requires rustc-dev"]
fn selected_unit_tests() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let request = "bstr@1.13.1";
    let graph = graph::load(repo, &[request.into()], false, &["--release".into()])?;
    let id = graph::root_key(&graph, request)?;
    let p = &graph[&id];
    ensure!(
        graph::order(&graph).len() == 2
            && p.features == ["alloc", "std"]
            && graph["memchr"].features == ["alloc", "default", "std"],
        "unexpected byte release graph"
    );
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let stage = crate::resources::snapshot(p, &root.join("stage"))?;
    let r = Resolver::new(&graph)?;
    provider_edits(&stage.src, &id, p, &r)?;
    let evidence = r.test_evidence(p)?.context("missing selected test metadata")?;
    let args = dev_edges(root, p, &evidence)?;
    checked(&mut crate::compare::reference_library(root, &search(root), "memchr", &graph["memchr"], &r)?)?;
    let original = run(root, p, &p.src, &args)?;
    ensure!(run(root, p, &stage.src, &args)? == original, "different projected tests");
    ensure!(r.test_evidence(p)? == Some(evidence), "changed byte test inputs");
    crate::resources::verify(&stage)?;
    eprintln!("{} upstream unit tests passed in both optimized Rust builds", original.len());
    Ok(())
}
