//! Exercise the libraries' own tests on top of the two release graphs.
use super::*;

pub(super) const CLIENTS: &[(&str, usize)] = &[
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
];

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
    Ok(result.lines().filter_map(|s| s.strip_prefix("test ")?.strip_suffix(" ... ok")).map(String::from).collect())
}

pub(super) fn compare(
    name: &str,
    graph: &Graph,
    projected: &Package,
    dirs: (&Path, &Path),
    resolver: &Resolver<'_>,
) -> Result<usize> {
    let Some(&(_, count)) = CLIENTS.iter().find(|(id, _)| *id == name) else { return Ok(0) };
    let original = &graph[name];
    let mut imports = original.deps.iter().map(|k| (original.extern_name(k), ident(k))).collect::<BTreeMap<_, _>>();
    // The lexer uses a transitive release library directly in one
    // test. Only attach the same unit that the dev graph selected.
    if let Some(evidence) = resolver.test_evidence(original)? {
        let extra = evidence["supplemental_test_dependencies"].as_object().context("missing test imports")?;
        for (alias, selected) in extra {
            let (key, p) =
                graph.iter().find(|(_, p)| selected["package_id"] == p.package_id).context("additional dev library")?;
            ensure!(
                selected["features"] == json!(p.features)
                    && selected["reuse_transitive"]["source_sha256"] == crate::emit::hash(&p.src)?
                    && selected["reuse_transitive"]["build_inputs"] == crate::script::build_inputs(p)?
                    && imports.insert(alias.clone(), ident(key)).is_none(),
                "unverified dev import {alias} for {name}"
            );
        }
    }
    let cases = execute(name, original, dirs.0, &imports, resolver)?;
    ensure!(
        cases.len() == count && execute(name, projected, dirs.1, &imports, resolver)? == cases,
        "different {name} tests"
    );
    eprintln!("{count} original and projected {name} tests passed");
    Ok(count)
}
