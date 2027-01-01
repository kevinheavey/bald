//! A Rust-only allocation trace. Link the same workspace test helper
//! into both executables. It has no runtime dependencies of its own.
use super::*;

#[test]
#[ignore = "requires locked byte libraries, the workspace allocation counter and rustc-dev"]
fn selected_transfer_counts() -> Result<()> {
    let translator = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = translator.ancestors().nth(3).unwrap();
    let flags = ["--release".to_owned()];
    let helper = "bald-test-support-alloc";
    let mut graph = graph::load(repo, &["bstr@1.13.1".to_owned()], false, &flags)?;
    let counter = graph::load(repo, &[helper.to_owned()], false, &flags)?;
    let h = &counter[helper];
    ensure!(
        graph::order(&graph) == ["memchr", "bstr"]
            && graph["bstr"].features == ["alloc", "std"]
            && graph["memchr"].features == ["alloc", "default", "std"]
            && graph::order(&counter) == [helper]
            && h.deps.is_empty()
            && h.features.is_empty()
            && h.src == repo.join("crates").join(helper).join("src"),
        "changed allocation test inputs"
    );
    graph.insert(helper.to_owned(), h.clone());
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let [a, b, src] = ["original", "projected", "client"].map(|s| root.join(s));
    for dir in [&a, &b, &src] {
        fs::create_dir(dir)?;
    }
    let record = units(&graph)?;
    for key in ["memchr", helper] {
        let name = ident(key);
        checked(&mut crate::compare::reference_library(&a, &search(&a), &name, &graph[key], &r)?)?;
        let lib = format!("lib{name}.rlib");
        fs::hard_link(a.join(&lib), b.join(&lib))?;
    }
    let p = &graph["bstr"];
    checked(&mut crate::compare::reference_library(&a, &search(&a), "bstr", p, &r)?)?;
    let source = translator.join("fixtures/byte_allocations.rs");
    let original = crate::reports::digest(&source)?;
    let libs = ["bstr", "bald_test_support_alloc"];
    let before = check_case(&a, &libs, &source, &graph, &r)?;
    let stage = crate::resources::snapshot(p, &root.join("provider"))?;
    let edits = provider_edits(&stage.src, "bstr", p, &r)?;
    let labels = BTreeMap::from([("memchr".to_owned(), "//original".to_owned())]);
    overlay::apply((root, &labels), &stage.src, "bstr", p, &r, (None, None), &edits)?;
    checked(&mut crate::compare::reference_library(&b, &search(&b), "bstr", &stage, &r)?)?;
    let client = src.join("main.rs");
    fs::copy(&source, &client)?;
    let label = format!("//{}", stage.src.parent().unwrap().strip_prefix(root)?.display());
    let linked = [("bstr", label.as_str()), ("bald_test_support_alloc", "//original")];
    let result = overlay::driver(root, &linked, &externs(&a, &libs), &search(&a), &src, &r)?.context("no provider")?;
    ensure!(result["files"][0]["file"] == "main.rs", "missing allocation driver edits");
    let after = check_case(&b, &libs, &client, &graph, &r)?;
    ensure!(before == after && before.stderr.is_empty(), "different byte transfer traces");
    ensure!(std::str::from_utf8(&before.stdout)?.lines().count() == 114, "unexpected allocation coverage");
    ensure!(record == units(&graph)? && original == crate::reports::digest(&source)?, "changed allocation inputs");
    crate::resources::verify(&stage)?;
    eprintln!("114 allocation cases matched with the same test counter");
    Ok(())
}
