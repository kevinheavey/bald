//! Compile the workspace's own integration targets against the two Rust
//! graphs. Select test imports through Cargo. Do not amalgamate targets
//! (the script-wrap allocator test in particular must run by itself).
use super::*;

const HELPERS: [&str; 3] = ["bald-test-support-alloc", "bald-test-support-par", "bald-test-support-codecs"];

fn selected(repo: &Path, roots: &BTreeSet<String>) -> Result<Vec<Value>> {
    // A test-only Cargo resolution can e.g. lose bytemuck's avx512_simd,
    // change nix features or select a different set of hash functions.
    // Select additional workspace roots for feature unification only.
    let anchors = [
        "bald-pe-image-relocations",
        "bald-pe-archive-offers",
        "bald-output-prepare",
        "bald-subprocess",
        "bald-output-retain-sparse",
        "bald-output-lease",
        "bald-jobserver-unix",
        "bald-input-storage",
    ];
    let mut cargo = Command::new("cargo");
    cargo.current_dir(repo).env("RUSTC_BOOTSTRAP", "1").env("CARGO_INCREMENTAL", "0").args([
        "test",
        "--locked",
        "--tests",
        "--no-run",
        "--release",
        "--target",
        TARGET,
        "-Z",
        "unstable-options",
        "--unit-graph",
    ]);
    for root in roots.iter().map(String::as_str).chain(anchors) {
        cargo.args(["-p", root]);
    }
    let run = cargo.output()?;
    ensure!(run.status.success(), "Cargo tests: {}", String::from_utf8_lossy(&run.stderr));
    let mut graph: Value = serde_json::from_slice(&run.stdout)?;
    ensure!(graph["version"] == 1, "unsupported Cargo test graph");
    Ok(serde_json::from_value(graph["units"].take())?)
}

fn imports(all: &[Value], unit: &Value) -> Result<BTreeMap<String, String>> {
    let mut names = BTreeMap::new();
    for d in unit["dependencies"].as_array().context("missing test imports")? {
        let i = d["index"].as_u64().context("missing test edge")? as usize;
        let dep = all.get(i).context("invalid test edge")?;
        if dep["platform"] != TARGET || dep["target"]["kind"] != json!(["lib"]) {
            ensure!(unit["mode"] == "build", "unexpected host dependency of integration test");
            continue;
        }
        let name = dep["target"]["name"].as_str().context("unnamed test library")?;
        let alias = d["extern_crate_name"].as_str().context("unnamed test import")?;
        ensure!(
            dep["mode"] == "build" && names.insert(alias.to_owned(), name.to_owned()).is_none(),
            "ambiguous test import {alias}"
        );
    }
    Ok(names)
}

fn verify(all: &[Value], packages: &BTreeMap<String, &Package>) -> Result<()> {
    let mut checked = BTreeSet::new();
    let mut required = BTreeSet::new();
    for u in all {
        if u["platform"] != TARGET || u["mode"] != "build" || u["target"]["kind"] != json!(["lib"]) {
            continue;
        }
        let name = u["target"]["name"].as_str().context("anonymous library")?;
        let Some(p) = packages.get(name) else { continue };
        let expected = p.deps.iter().map(|key| (p.extern_name(key), ident(key))).collect::<BTreeMap<_, _>>();
        required.extend(expected.values().cloned());
        ensure!(
            checked.insert(name)
                && u["pkg_id"] == p.package_id
                && u["features"] == json!(p.features)
                && u["profile"] == p.profile
                && u["target"]["src_path"] == json!(p.src.join("lib.rs"))
                && imports(all, u)? == expected,
            "different test selection for {name}"
        );
    }
    // Eight release-only leaves have no integration targets. Every
    // library imported by a test, even through a helper, must be checked.
    ensure!(checked.len() == 189, "review shared test libraries ({})", checked.len());
    ensure!(required.iter().all(|d| checked.contains(d.as_str())), "unchecked transitive test import");
    eprintln!("{} libraries checked against the Cargo test graph", checked.len());
    Ok(())
}

fn execute(path: &Path, standalone: bool) -> Result<BTreeSet<String>> {
    let tmp = tempfile::tempdir()?;
    let run = |args: &[&str]| -> Result<String> {
        let out = Command::new(path).current_dir(tmp.path()).env_remove("BALD_TEST_LOCALE").args(args).output()?;
        ensure!(
            out.status.success() && out.stderr.is_empty(),
            "integration target failed: {} {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        Ok(String::from_utf8(out.stdout)?)
    };
    let listing = run(&["--list", "--format=terse"])?;
    let tests =
        listing.lines().filter_map(|line| line.strip_suffix(": test")).map(String::from).collect::<BTreeSet<_>>();
    ensure!(!tests.is_empty() && tests.len() == listing.lines().count(), "incomplete list {listing}");
    if standalone {
        ensure!(listing == "main: test\n" && run(&[])?.is_empty(), "unrecognized allocation test");
    } else {
        // A locale test starts children with their own libtest output.
        // Require the outer report in addition to all their exit codes.
        let out = run(&["--test-threads=1", "--color=never", "--format=pretty"])?;
        let summary =
            format!("test result: ok. {} passed; 0 failed; 0 ignored; 0 measured; 0 filtered out", tests.len());
        ensure!(
            out.lines().rev().find(|l| l.starts_with("test result:")).is_some_and(|s| s.starts_with(&summary)),
            "incomplete integration run: {out}"
        );
    }
    Ok(tests)
}

fn compare(
    all: &[Value],
    u: &Value,
    package: &Package,
    packages: &BTreeMap<String, &Package>,
    resolver: &Resolver<'_>,
    dirs: [&Path; 2],
) -> Result<usize> {
    let src = Path::new(u["target"]["src_path"].as_str().context("missing test path")?);
    let name = u["target"]["name"].as_str().context("missing test name")?;
    let base = package.src.parent().context("missing package directory")?;
    let tests = base.join("tests");
    ensure!(
        u["platform"] == TARGET
            && u["features"] == json!(package.features)
            && u["profile"] == package.profile
            && u["target"]["edition"] == package.edition
            && src.parent() == Some(tests.as_path())
            && !src.is_symlink(),
        "changed test target {name}"
    );
    let stamp = crate::emit::hash(&tests)?;
    if fs::read_to_string(src)?.starts_with("#![cfg(kani)]") {
        return Ok(0);
    }
    let standalone = name == "allocations";
    if standalone {
        let manifest = fs::read_to_string(base.join("Cargo.toml"))?;
        ensure!(manifest.contains("[[test]]\nname = \"allocations\"\nharness = false"), "expected standalone target");
    }
    let deps = imports(all, u)?;
    let mut reference = None;
    for dir in dirs {
        let mut build = Command::new("rustc");
        crate::resolve::configure_cargo(&mut build, package);
        let binary = dir.join("suite");
        build.env("CARGO_CRATE_NAME", name).args([
            "--target",
            TARGET,
            "--edition",
            &package.edition,
            "-O",
            "--crate-name",
            name,
            "-L",
            &search(dir),
        ]);
        if standalone {
            build.args(["--cfg", "test"]);
        } else {
            build.arg("--test");
        }
        for (alias, dependency) in &deps {
            let library = packages.get(dependency).context("unselected test dependency")?;
            resolver.host_tools(&mut build, library, false)?;
            let path = dir.join(format!("lib{dependency}.rlib"));
            ensure!(path.is_file(), "missing {dependency} for {name}");
            build.arg("--extern").arg(format!("{alias}={}", path.display()));
        }
        checked(build.arg(src).arg("-o").arg(&binary))?;
        let cases = execute(&binary, standalone)?;
        if let Some(before) = reference {
            ensure!(before == cases && stamp == crate::emit::hash(&tests)?, "changed tests for {name}");
            return Ok(cases.len());
        }
        reference = Some(cases);
    }
    bail!("missing second run")
}

#[test]
#[ignore = "compiles the release graph and both sets of workspace integration tests"]
fn integration_targets() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let graph = release_family(&["bald-bumpalloc", "mold-mimalloc-sys", "bald-cache-codec"])?;
    let order = graph::order(&graph);
    let mut clients = BTreeSet::from([graph::root_key(&graph, "bstr@1.13.1")?]);
    for key in &order {
        if !graph[key].deps.is_disjoint(&clients) {
            clients.insert(key.clone());
        }
    }
    clients.retain(|k| !graph[k].external && graph[k].src.parent().is_some_and(|p| p.join("tests").is_dir()));
    ensure!(clients.len() == 35 && graph.len() == 194, "review integration test coverage");
    let all = selected(repo, &clients)?;
    let (helpers, _) = graph::reach(repo, &HELPERS.map(String::from), &["--release".into()])?;
    let mut packages: BTreeMap<_, _> = graph.iter().map(|(name, p)| (ident(name), p)).collect();
    for key in HELPERS {
        let p = &helpers[key];
        ensure!(
            p.script.is_none()
                && p.procedures.is_empty()
                && p.blockers.is_empty()
                && packages.insert(ident(key), p).is_none(),
            "unrecognized test helper {key}"
        );
    }
    verify(&all, &packages)?;
    let before = units(&graph)?;
    let test_inputs = units(&helpers)?;
    let resolver = Resolver::for_translation(&graph, &order)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let [a, b] = ["original", "projected"].map(|s| root.join(s));
    for dir in [&a, &b] {
        fs::create_dir(dir)?;
    }
    labels_with_views(root, &graph, &order, &resolver, &a, &b, Scope::Release)?;
    for key in HELPERS {
        for dir in [&a, &b] {
            checked(&mut crate::compare::reference_library(dir, &search(dir), &ident(key), &helpers[key], &resolver)?)?;
        }
    }
    let mut results = BTreeMap::new();
    let mut inactive = 0;
    let mut failures = Vec::new();
    for u in &all {
        if u["mode"] != "test" || u["target"]["kind"] != json!(["test"]) {
            continue;
        }
        let Some(key) = clients.iter().find(|n| graph[*n].package_id == u["pkg_id"]) else { continue };
        let name = format!("{key}/{}", u["target"]["name"].as_str().context("unnamed test")?);
        match compare(&all, u, &graph[key], &packages, &resolver, [&a, &b]) {
            Ok(0) => inactive += 1,
            Ok(count) => {
                eprintln!("{name}: {count} integration tests matched");
                ensure!(results.insert(name, count).is_none(), "duplicate test");
            }
            Err(e) => {
                eprintln!("failed {name}: {e:#}");
                failures.push(name);
            }
        }
    }
    let count = results.values().sum::<usize>();
    ensure!(failures.is_empty(), "failed integration comparisons: {failures:?}");
    ensure!(
        before == units(&graph)? && all == selected(repo, &clients)? && test_inputs == units(&helpers)?,
        "changed test inputs"
    );
    ensure!(
        (results.len(), count, inactive) == (186, 630, 6),
        "review coverage: {} targets, {count} tests, {inactive} inactive",
        results.len()
    );
    eprintln!("{} targets, {count} tests, {inactive} inactive Kani targets", results.len());
    Ok(())
}
