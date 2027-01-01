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

// Extract examples only from the untouched crate. The last stage moves
// a trait method, so its callers also have to go through the client
// translator. Use rustdoc's own bundle and unmodified test runner.
fn projected_examples(root: &Path, p: &Package, r: &Resolver<'_>, changes: &[Value]) -> Result<Output> {
    let saved = root.join("examples");
    let bundle = saved.join(format!("merged_doctest_{}_0", p.edition));
    let name = format!("doctest_bundle_{}", p.edition);
    ensure!(fs::read_dir(&saved)?.count() == 1 && bundle.is_dir(), "review upstream example partition");
    let client = Package {
        src: root.join("doctests/src"),
        edition: p.edition.clone(),
        profile: p.profile.clone(),
        deps: BTreeSet::from(["bstr".to_owned()]),
        ..Default::default()
    };
    fs::create_dir_all(&client.src)?;
    let entry = client.src.join("lib.rs");
    let original = bundle.join(format!("{name}.rs"));
    let runner = bundle.join(format!("doctest_runner_{}.rs", p.edition));
    let before = crate::reports::digest(&original)?;
    let tests = crate::reports::digest(&runner)?;
    fs::copy(&original, &entry)?;
    let details = &changes[0]["details"];
    let family = details["family"].as_str().context("missing byte family")?;
    let mut keys: vector::Queries = serde_json::from_value(details.clone())?;
    keys.select_receiver(changes)?;
    let mut plan = consumer::Plan::with_inputs(serde_json::from_value(changes[1]["shared_inputs"].clone())?);
    plan.add(&client.src, &r.byte_strings(&name, &client, &client.src, false, "client")?, family, &keys)?;
    let files = plan.rewrite(&client.src, family, Some("bstr"))?;
    ensure!(
        files.len() == 1 && fs::read_to_string(&entry)?.matches("::__BaldBorrowedText").count() == 1,
        "missing borrowed text example"
    );
    let rustc = || {
        let mut cmd = Command::new("rustc");
        crate::resolve::configure_cargo(&mut cmd, p);
        cmd.current_dir(root)
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--target", TARGET, "--edition", &p.edition, "-Copt-level=3", "-L", &search(root)])
            .args(["--extern=bstr=libbstr.rlib", "--extern=memchr=libmemchr.rlib"]);
        cmd
    };
    checked(rustc().args(["--crate-name", &name, "--crate-type=lib"]).arg(entry))?;
    let exe = root.join("example-tests");
    checked(rustc().arg(format!("--extern={name}=lib{name}.rlib")).arg(&runner).arg("-o").arg(&exe))?;
    ensure!(
        before == crate::reports::digest(&original)? && tests == crate::reports::digest(&runner)?,
        "changed upstream examples"
    );
    Ok(Command::new(exe).current_dir(root).arg("--test-threads=1").output()?)
}

fn examples(
    root: &Path,
    p: &Package,
    library: &Package,
    r: &Resolver<'_>,
    changes: &[Value],
) -> Result<BTreeSet<String>> {
    checked(&mut crate::compare::reference_library(root, &search(root), "bstr", library, r)?)?;
    let out = if changes.is_empty() {
        let mut rustdoc = Command::new("rustdoc");
        crate::resolve::configure_cargo(&mut rustdoc, p);
        if p.src == library.src {
            rustdoc.arg("--persist-doctests").arg(root.join("examples"));
        }
        rustdoc
            .current_dir(p.src.parent().context("missing dependency manifest")?)
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--test", "-Zunstable-options", "--merge-doctests=yes", "--test-args=--test-threads=1"])
            .args(["--test-run-directory", root.to_str().context("invalid directory")?, "--color=never"])
            .args(["--target", TARGET, "--edition", &p.edition, "-Copt-level=3", "--crate-name=bstr"])
            .args(["-L", &search(root)])
            .arg(format!("--extern=bstr={}", root.join("libbstr.rlib").display()))
            .arg(format!("--extern=memchr={}", root.join("libmemchr.rlib").display()))
            .arg("src/lib.rs")
            .output()?
    } else {
        projected_examples(root, p, r, changes)?
    };
    let stdout = std::str::from_utf8(&out.stdout)?;
    let tests = stdout.lines().filter(|s| s.starts_with("test src/")).map(String::from).collect::<BTreeSet<_>>();
    ensure!(
        out.status.success()
            && tests.iter().filter(|s| s.ends_with(" ... ok")).count() == 158
            && tests.iter().filter(|s| s.ends_with(" ... ignored")).count() == 6
            && stdout.contains("158 passed; 0 failed; 6 ignored; 0 measured; 0 filtered out"),
        "unexpected upstream doctests: {stdout} {}",
        String::from_utf8_lossy(&out.stderr)
    );
    // A mixed reference pair has equality but no blanket ordering. A
    // needlessly broad macro expansion could make invalid code compile.
    let negative = root.join("mixed.rs");
    fs::write(
        &negative,
        r#"use bstr::{ByteSlice, ByteVec};
pub fn order(mut v: Vec<u8>, needle: &str) -> bool { v.as_bstring_mut() < needle }
pub fn other(v: &[u8], needle: &mut str) -> bool { v.as_bstr() < needle }
"#,
    )?;
    let out = Command::new("rustc")
        .current_dir(root)
        .args(["--edition", &p.edition, "--crate-type=lib", "--emit=metadata", "--error-format=short"])
        .args(["--target", TARGET, "-L", &search(root), "--extern=bstr=libbstr.rlib", "mixed.rs"])
        .output()?;
    let errors = std::str::from_utf8(&out.stderr)?;
    for line in [2, 3] {
        ensure!(
            !out.status.success()
                && errors.lines().any(|s| s.starts_with(&format!("mixed.rs:{line}:"))
                    && (s.contains("error[E0308]") || s.contains("error[E0277]"))),
            "expected rejection of mixed ordering at line {line}: {errors}"
        );
    }
    Ok(tests)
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
    let mut changes = initial_edits(&stage.src, &id, p, &r)?;
    let evidence = r.test_evidence(p)?.context("missing selected test metadata")?;
    let args = dev_edges(root, p, &evidence)?;
    checked(&mut crate::compare::reference_library(root, &search(root), "memchr", &graph["memchr"], &r)?)?;
    let original = run(root, p, &p.src, &args)?;
    ensure!(run(root, p, &stage.src, &args)? == original, "different projected tests");
    let docs = examples(root, p, p, &r, &[])?;
    ensure!(examples(root, p, &stage, &r, &[])? == docs, "different projected doctests");
    slice_defaults(&stage.src, &id, p, &r)?;
    ensure!(run(root, p, &stage.src, &args)? == original, "different slice-default tests");
    ensure!(examples(root, p, &stage, &r, &[])? == docs, "different slice-default doctests");
    // Exercise the final byte algorithms, including sealed view reuse,
    // against the original Rust scanner without the Rattle vector facade.
    changes.push(word_search(&stage.src, &id, p, &r)?);
    ensure!(run(root, p, &stage.src, &args)? == original, "different byte search tests");
    ensure!(examples(root, p, &stage, &r, &[])? == docs, "different byte search doctests");
    changes.push(crate::byte_machine::project_validation(&stage.src, &id, p, &r)?);
    ensure!(run(root, p, &stage.src, &args)? == original, "different validator tests");
    ensure!(examples(root, p, &stage, &r, &changes)? == docs, "different validator doctests");
    ensure!(r.test_evidence(p)? == Some(evidence), "changed byte test inputs");
    crate::resources::verify(&stage)?;
    eprintln!("{} unit tests and 158 doctests passed in all five optimized Rust builds", original.len());
    Ok(())
}
