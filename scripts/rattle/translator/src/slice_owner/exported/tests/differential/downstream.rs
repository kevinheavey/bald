//! Exercise the libraries' own tests on top of the two release graphs.
use super::*;

pub(super) const CLIENTS: &[(&str, usize)] = &[
    ("bald-input-cache-index", 5),
    ("bald-symbol-pattern", 4),
    ("bald-coff-tail-merge", 1),
    ("bald-version-script", 1),
    ("bald-version-script-lex", 1),
    ("bald-version-script-parse", 1),
    ("bald-version-script-exact", 3),
    ("bald-version-wildcards", 1),
    ("bald-script-file-match", 7),
    ("bald-pe-export", 5),
    ("bald-pe-export-request", 4),
    ("bald-pe-implib-names", 2),
    ("bald-args-macho", 1),
    ("bald-input-script", 2),
    ("bald-layout-script-phdr-expr", 7),
    ("bald-reproduce", 6), // the drive-letter test is Windows-only
    ("bald-script", 30),
    ("bald-script-dot-offset", 3),
    ("bald-script-empty-policy", 5),
    ("bald-script-fill-eval", 1),
    ("bald-script-locations", 1),
    ("bald-script-parse", 2),
    ("bald-script-parse-selectors", 2),
    ("bald-script-spec-index", 2),
    ("bald-script-wrap", 4),
];

/// The same historical survey intersection as audit/byte_family.py.
/// This decides test coverage only. It never prunes a dependency.
pub(super) fn cohort(graph: &Graph) -> Result<Vec<String>> {
    let mut included = BTreeSet::from([graph::root_key(graph, "bstr@1.13.1")?]);
    let mut other = BTreeSet::new();
    for root in ["bald-parallel-write", "crc32fast", "zlib-rs", "fearless_simd"] {
        other.insert(graph::root_key(graph, root)?);
    }
    for name in graph::order(graph) {
        let deps = &graph[&name].deps;
        if !deps.is_disjoint(&included) {
            included.insert(name.clone());
        }
        if !deps.is_disjoint(&other) {
            other.insert(name);
        }
    }
    let units: Vec<_> = included.difference(&other).cloned().collect();
    ensure!(included.len() == 1030 && units.len() == 52, "review the byte survey cohort");
    Ok(units)
}

// Check the inputs to generation separately from the byte rewrite. A
// release library can pass the reference driver suite while a later
// --test metadata check of the staged source loses a sibling resource
// or a dev helper's build output.
#[test]
#[ignore = "stages all release byte clients and their private Cargo test inputs"]
fn release_client_inputs() -> Result<()> {
    let mut graph = release_graph()?;
    let clients = cohort(&graph)?;
    let needed = graph::closure(&graph, &clients)?;
    graph.retain(|key, _| needed.contains(key));
    let r = Resolver::new(&graph)?;
    let mut extras = BTreeSet::new();
    let mut resources = BTreeSet::new();
    let order = graph::order(&graph);
    ensure!(order.len() == graph.len(), "incomplete release staging graph");
    for name in &order {
        let p = &graph[name];
        if !clients.contains(name) {
            // A client can use the same procedural derive as a library
            // outside the byte cohort. Recreate its normal metadata first.
            crate::emit::replay_derives(name, p, &r)?;
            continue;
        }
        let id = ident(name);
        let tmp = tempfile::tempdir()?;
        let src = tmp.path().join("src");
        if let Err(e) = r.check_lints(&id, p, &p.src, true) {
            ensure!(crate::test_scope::needs_test_metadata(p, &format!("{e:#}")), "{name}: {e:#}");
            ensure!(r.supply_tests(&id, p)?, "missing test inputs for {name}");
            r.check_lints(&id, p, &p.src, true)?;
            extras.insert(name.as_str());
        }
        let evidence = r.test_evidence(p)?;
        let edits = crate::emit::prepare(&src, &id, p, &r).with_context(|| format!("staging {name}"))?;
        for test in [false, true] {
            r.check_lints(&id, p, &src, test).with_context(|| format!("checking {name}, test={test}"))?;
        }
        if edits.iter().any(|e| e["rule"] == "relocate-input") {
            resources.insert(name.as_str());
        }
        ensure!(evidence == r.test_evidence(p)?, "test metadata changed for {name}");
        eprintln!("staged library and test inputs for {name}");
    }
    ensure!(resources.contains("bald-reproduce"), "missing test-only option schema");
    for name in ["bald-script-locations", "bald-layout-script-phdr-expr"] {
        ensure!(extras.contains(name), "missing test helper for {name}");
    }
    eprintln!("{} byte libraries, {} supplemental test graphs, {resources:?}", clients.len(), extras.len());
    Ok(())
}

// Most direct importers have a second blocker in their Rattle graph.
// Use their real release closures in Rust. Test configurations belong to
// the direct importers here. Pulling in intermediate packages' own dev
// graphs would change the selected release features (e.g. nix/mman).
#[test]
#[ignore = "checks both Rust configurations of every direct release byte client"]
fn all_direct_clients() -> Result<()> {
    let mut graph = release_graph()?;
    let provider = graph::root_key(&graph, "bstr@1.13.1")?;
    let direct = graph.iter().filter(|(_, p)| p.deps.contains(&provider)).map(|(n, _)| n.clone()).collect::<Vec<_>>();
    let needed = graph::closure(&graph, &direct)?;
    ensure!(direct.len() == 47 && needed.len() == 585, "review the direct byte graph");
    graph.retain(|key, _| needed.contains(key));
    let tmp = tempfile::tempdir()?;
    let changed = check_metadata(&graph, tmp.path(), &direct.into_iter().collect())?;
    ensure!(changed.contains("bald-version-script") && changed.contains("bald-symbol-pattern"), "missing byte clients");
    Ok(())
}

fn execute(
    name: &str,
    package: &Package,
    dir: &Path,
    imports: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
) -> Result<BTreeSet<String>> {
    let binary = dir.join("unit-tests");
    let mut rustc = Command::new("rustc");
    crate::resolve::configure_cargo(&mut rustc, package);
    resolver.host_tools(&mut rustc, package, true)?;
    rustc.args([
        "--test",
        "--target",
        TARGET,
        "--edition",
        &package.edition,
        "-O",
        "--crate-name",
        &ident(name),
        "-L",
        &search(dir),
    ]);
    for (alias, dependency) in imports {
        let path = dir.join(format!("lib{dependency}.rlib"));
        ensure!(path.is_file(), "missing test dependency {alias}");
        rustc.arg("--extern").arg(format!("{alias}={}", path.display()));
    }
    checked(rustc.arg(package.src.join("lib.rs")).arg("-o").arg(&binary))?;
    let work = tempfile::tempdir()?;
    let out = Command::new(binary)
        .current_dir(work.path())
        .args(["--test-threads=1", "--color=never", "--format=pretty"])
        .output()?;
    let result = std::str::from_utf8(&out.stdout)?;
    ensure!(
        out.status.success() && out.stderr.is_empty() && result.contains("0 failed; 0 ignored"),
        "{name} tests failed: {result} {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let cases = result
        .lines()
        .filter_map(|s| s.strip_prefix("test ")?.strip_suffix(" ... ok"))
        .map(String::from)
        .collect::<BTreeSet<_>>();
    let summary = format!("test result: ok. {} passed; 0 failed; 0 ignored; 0 measured; 0 filtered out", cases.len());
    ensure!(result.lines().any(|line| line.starts_with(&summary)), "incomplete {name} test report: {result}");
    Ok(cases)
}

// Some tests need additional workspace libraries, for example a
// compiler environment with all of its hooks enabled. Reproduce the
// locked dev selection without changing any release dependency.
fn helper(alias: &str, selected: &Value, graph: &Graph, dirs: (&Path, &Path), resolver: &Resolver<'_>) -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = alias.replace('_', "-");
    let features: Vec<String> = serde_json::from_value(selected["features"].clone())?;
    let mut flags = vec!["--release".into(), "--no-default-features".into()];
    if !features.is_empty() {
        flags.extend(["--features".into(), features.join(",")]);
    }
    let (extra, _) = graph::reach(repo, std::slice::from_ref(&name), &flags)?;
    let p = extra.get(&name).context("missing dev library")?;
    let stamp = crate::emit::hash(&p.src)?;
    let shared = &selected["shared"];
    ensure!(
        !p.external
            && p.package_id == selected["package_id"]
            && features == p.features
            && p.script.is_none()
            && p.procedures.is_empty()
            && p.blockers.is_empty()
            && (p.deps.is_empty() || shared["source_sha256"] == stamp)
            && p.deps.iter().all(|dep| graph.get(dep).is_some_and(|v| {
                v.package_id == extra[dep].package_id && v.features == extra[dep].features && v.src == extra[dep].src
            })),
        "unverified helper {alias}"
    );
    for dir in [dirs.0, dirs.1] {
        checked(&mut crate::compare::reference_library(dir, &search(dir), alias, p, resolver)?)?;
    }
    ensure!(stamp == crate::emit::hash(&p.src)?, "changed helper {alias}");
    Ok(())
}

pub(super) fn compare(
    graph: &Graph,
    clients: &BTreeMap<String, Package>,
    dirs: (&Path, &Path),
    resolver: &Resolver<'_>,
) -> Result<usize> {
    let mut tests = 0;
    for &(name, count) in CLIENTS {
        let original = &graph[name];
        let projected = clients.get(name).with_context(|| format!("missing client {name}"))?;
        let mut imports = original.deps.iter().map(|k| (original.extern_name(k), ident(k))).collect::<BTreeMap<_, _>>();
        let evidence = resolver.test_evidence(original)?;
        if let Some(ref record) = evidence {
            let extra = record["supplemental_test_dependencies"].as_object().context("missing test imports")?;
            for (alias, selected) in extra {
                if let Some((key, p)) = graph.iter().find(|(_, p)| selected["package_id"] == p.package_id) {
                    let stamp = crate::emit::hash(&p.src)?;
                    let reuse = &selected["reuse_transitive"];
                    let shared = &selected["shared"];
                    ensure!(
                        alias == &ident(key)
                            && selected["features"] == json!(p.features)
                            && ((reuse["source_sha256"] == stamp
                                && reuse["build_inputs"] == crate::script::build_inputs(p)?)
                                || (shared["source_sha256"] == stamp
                                    && shared["package_id"] == p.package_id
                                    && p.script.is_none())),
                        "unverified dev import {alias} for {name}"
                    );
                } else {
                    ensure!(!graph.keys().any(|k| ident(k) == *alias), "conflicting helper {alias}");
                    helper(alias, selected, graph, dirs, resolver)?;
                }
                ensure!(imports.insert(alias.clone(), alias.clone()).is_none(), "duplicate dev import {alias}");
            }
        }
        let cases = execute(name, original, dirs.0, &imports, resolver)?;
        ensure!(cases.len() == count, "review {name} tests {cases:?}");
        ensure!(execute(name, projected, dirs.1, &imports, resolver)? == cases, "different {name} tests");
        ensure!(resolver.test_evidence(original)? == evidence, "changed test inputs for {name}");
        crate::resources::verify(projected)?;
        eprintln!("{count} original and projected {name} tests passed");
        tests += cases.len();
    }
    Ok(tests)
}
