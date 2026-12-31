//! Check the original PE reader and the wire codec, including the caller
//! that forwards a width into a method in a separate package.
use super::*;

fn tests(repo: &Path, wrapper: &Path, dir: &Path, edits: &BTreeMap<String, Applied>) -> Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    for change in edits.values() {
        let file = dir.join("overlay").join(change.patch.path.strip_prefix("/")?);
        fs::create_dir_all(file.parent().unwrap())?;
        fs::copy(&change.patch.file, file)?;
    }
    fs::write(dir.join("bindings-only"), "")?;
    let out = Command::new("cargo")
        .current_dir(repo)
        .env("REACH_DIR", dir)
        .env("RUSTC_WRAPPER", wrapper)
        .env("CARGO_INCREMENTAL", "0")
        .args([
            "test",
            "--lib",
            "--release",
            "--quiet",
            "--offline",
            "--locked",
            "-j2",
            "--target",
            graph::TARGET,
            "-p",
            "bald-cache-codec",
            "--target-dir",
        ])
        .arg(dir.join("build"))
        .args(["--", "--test-threads=1", "--format", "pretty"])
        .output()?;
    ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout)?;
    let names = text
        .lines()
        .filter_map(|s| s.strip_prefix("test ")?.strip_suffix(" ... ok"))
        .map(str::to_owned)
        .collect::<Vec<_>>();
    ensure!(
        names.len() == 10 && text.contains("10 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;"),
        "{text}"
    );
    Ok(names)
}

#[test]
#[ignore = "requires the locked Bald dependencies in the Cargo cache"]
fn locked_widths() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let wrapper = root.join("capture");
    build_wrapper(&wrapper)?;
    let before = root.join("before");
    fs::create_dir(&before)?;
    fs::write(before.join("observe-widths"), "")?;
    let app = "bald-pe-incr-roots";
    let flags = ["--release".into(), "--lib".into()];
    let capture = |dir: &Path| trace(repo, &wrapper, dir, app, &flags);
    capture(&before)?;
    let mut graph = graph::load(repo, &[app.into()], false, &flags)?;
    crate::script::import(&mut graph, fs::File::open(before.join("cargo.jsonl"))?)?;
    let order = graph::order(&graph);
    let mut report = json!({});
    let changes = prepare(&before, &mut graph, &order, root, &mut report)?;
    ensure!(changes.len() == 2, "{report}");
    let width = &changes["bald-cache-codec"].patch.report;
    assert_eq!(width["selected_widths"], json!([8, 16, 20, 24, 40]));
    assert_eq!(width["additional_test_widths"], json!([12, 13]));
    assert_eq!(changes[app].patch.report["source"], "seeds.rs");
    let after = root.join("after");
    for change in changes.values() {
        let file = after.join("overlay").join(change.patch.path.strip_prefix("/")?);
        fs::create_dir_all(file.parent().unwrap())?;
        fs::copy(&change.patch.file, file)?;
    }
    fs::write(after.join("bindings-only"), "")?;
    capture(&after)?;
    let old = tests(repo, &wrapper, &root.join("old"), &BTreeMap::new())?;
    let new = tests(repo, &wrapper, &root.join("new"), &changes)?;
    assert_eq!(old, new);
    let edits = changes
        .into_iter()
        .map(|(n, edit)| {
            let name = order.iter().find(|s| **s == n).unwrap();
            (ident(name), (name, Layout::Width(Box::new(edit))))
        })
        .collect();
    layout::validate(&before, &after, &BTreeMap::new(), &edits)?;
    for n in [app, "bald-cache-codec"] {
        verify_source(
            &serde_json::from_slice::<Value>(&fs::read(before.join("units.json"))?)?["units"][ident(n)],
            graph[n].cargo_source.as_ref().unwrap(),
        )?;
    }
    Ok(())
}

// The library graph need not instantiate the iterator at all. A second
// observation with the independent client must find its actual widths.
#[test]
#[ignore = "requires the locked release iterator dependencies in the Cargo cache"]
fn locked_predecessor() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let wrapper = root.join("capture");
    build_wrapper(&wrapper)?;
    let before = root.join("before");
    fs::create_dir(&before)?;
    fs::write(before.join("observe-widths"), "")?;
    let app = "bald-par";
    let flags = ["--release".into(), "--lib".into()];
    let capture = |dir: &Path| trace(repo, &wrapper, dir, app, &flags);
    capture(&before)?;
    let mut graph = graph::load(repo, &[app.into()], false, &flags)?;
    crate::script::import(&mut graph, fs::File::open(before.join("cargo.jsonl"))?)?;
    let order = graph::order(&graph);
    let original = graph.clone();
    let mut report = json!({});
    let mut changes = prepare(&before, &mut graph, &order, root, &mut report)?;
    ensure!(changes.len() == 1, "expected one predecessor {report}");
    let change = changes.remove("rayon").context("missing predecessor")?;
    let data = &change.patch.report;
    eprintln!("checked widths {data}");
    ensure!(data["selected_widths"] == json!([]) && data["additional_test_widths"] == json!([]), "unexpected caller");
    let key = "rayon::slice::windows::ArrayWindows@2";
    assert_eq!(data["parameter"], key);
    assert_eq!(data["bounds"].as_array().unwrap().len(), 2);
    let after = root.join("after");
    let dest = after.join("overlay").join(change.patch.path.strip_prefix("/")?);
    fs::create_dir_all(dest.parent().unwrap())?;
    fs::copy(&change.patch.file, dest)?;
    fs::write(after.join("bindings-only"), "")?;
    capture(&after)?;
    let name = "rayon".to_owned();
    let edits = BTreeMap::from([(name.clone(), (&name, Layout::Width(Box::new(change))))]);
    layout::validate(&before, &after, &BTreeMap::new(), &edits)?;
    let client = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/reach/iterators.rs");
    let (rows, mir) = Resolver::new(&original)?.width_client(&order, &client)?;
    let mut index = Index::default();
    index.extend(&rows)?;
    ensure!(index.instances[key] == BTreeSet::from([1, 2, 8]), "different client widths");
    let err = Resolver::new(&graph)?.width_client(&order, &client).unwrap_err();
    ensure!(format!("{err:#}").contains("E0599"), "unexpected missing witnesses {err:#}");
    let (guard, sites) = local(&Resolver::new(&original)?, &original["rayon"], "rayon", false)?
        .previous
        .into_iter()
        .next()
        .context("missing provider")?;
    let (_, unit, _) = predecessor::propose(&original, &order, &index, &guard, &sites, &root.join("client"))?;
    graph.insert("rayon".into(), unit);
    let (updated, checked) = Resolver::new(&graph)?.width_client(&order, &client)?;
    ensure!(rows == updated, "changed client widths");
    let renamed = crate::mir_labels::compare(&mir, &checked)?;
    eprintln!("consumer uses {:?} with {renamed} renumbered allocations", index.instances[key]);
    Ok(())
}

// Run the ordinary projection, checked overlay, generator and Rattle
// probes together. Exercise the PE reader with the codec as a second
// Cargo root, so that Cargo can also select the hash library's std
// feature used by Bald. Its unit tests call alloc-only methods and use
// eprintln! even without std. This cannot provide a linker capture.
#[test]
#[ignore = "requires the locked PE dependencies and a staged Rattle workspace"]
fn locked_pe_mir() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let app = "bald-pe-incr-roots";
    let flags = ["--release", "--lib", "-p", "bald-cache-codec", "--features=twox-hash/std"].map(String::from);
    let graph = graph::load(repo, &[app.into()], false, &flags)?;
    assert_eq!(graph["twox_hash"].features, ["alloc", "std", "xxhash3_128", "xxhash3_64"]);
    let selection = selection(&graph, app, &[])?;
    let wrapper = root.join("capture");
    build_wrapper(&wrapper)?;
    let before = root.join("before");
    let after = root.join("after");
    let reports = root.join("report");
    let capture = |path: &Path| trace_for(repo, &wrapper, path, app, &flags, &selection.watch);
    fs::create_dir(&before)?;
    fs::write(before.join("observe-widths"), "")?;
    capture(&before)?;
    release_check_metadata(&before)?;
    streams::compact(&before)?;
    evaluate(repo, app, &[], &flags, (&before, &after), &reports, capture)?;
    let read = |name: &str| -> Result<Value> { Ok(serde_json::from_slice(&fs::read(reports.join(name))?)?) };
    let report = read("report.json")?;
    let plan = read("plan.json")?;
    let probes = read("probes.json")?;
    ensure!(report["validated"] == true && report["comparison"]["units"] == 6);
    assert_eq!(report["widths"]["bald-cache-codec"]["selected_widths"], json!([8, 16, 20, 24, 40]));
    assert_eq!(report["widths"]["bald-cache-codec"]["additional_test_widths"], json!([12, 13]));
    for name in [app, "bald-cache-codec"] {
        let changes = &plan["packages"][name]["transformations"][0];
        assert_eq!(changes["rule"], "positive const parameter");
        assert_eq!(changes["validated"], true);
        assert_eq!(changes["output_sha256"], report["widths"][name]["output_sha256"]);
    }
    assert_eq!(probes.as_object().unwrap().len(), 6);
    for name in selection.selected {
        assert_eq!(probes[&name], json!({"stage":"passed MIR"}), "{name}");
    }
    Ok(())
}
