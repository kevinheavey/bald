//! A gated reference can start resolving to a glob import after a
//! removal. Type checking alone cannot detect this case.
use super::*;
use crate::graph::Package;

#[test]
fn environment_projection_checks_typed_test_calls() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let src = scratch.path().join("input/src");
    fs::create_dir_all(&src)?;
    let file = src.join("lib.rs");
    let head = "pub unsafe fn clear(k:&str){unsafe{std::env::remove_var(k)};}";
    let input = format!("{head}\nfn x()->u8{{5}}\n#[test] fn test(){{assert_eq!(x(),5);}}");
    fs::write(&file, &input)?;
    let graph = Graph::from([("example".into(), Package { src, edition: "2024".into(), ..Default::default() })]);
    let r = crate::resolve::Resolver::new(&graph)?;
    let cut = Cut {
        path: file.clone(),
        range: 0..head.len(),
        owners: vec!["example:DefPathHash(1):clear".into()],
        reason: MUTATE_ENV,
    };
    let check = |name: &str| {
        let stage = scratch.path().join(name);
        fs::create_dir(&stage)?;
        local_check(&graph, &r, "example", std::slice::from_ref(&cut), &stage)
    };
    let (output, _) = check("plain")?;
    assert_eq!(fs::read_to_string(&file)?, input);
    assert!(!fs::read_to_string(output.src.join("lib.rs"))?.contains("remove_var"));
    let hidden = r#"
#[cfg(test)]
mod fallback {pub unsafe fn clear(_: &str) {}}
#[cfg(test)]
use fallback::*;
#[test]
fn keeps_pointer() { let _ = std::hint::black_box(clear as unsafe fn(&str)); }
"#;
    fs::write(&file, format!("{input}\n{hidden}"))?;
    let failure = check("shadow").unwrap_err();
    ensure!(format!("{failure:#}").contains("changed retained typed MIR"), "{failure:#}");
    Ok(())
}

#[test]
#[ignore = "requires the locked environment and parallel libraries and staged Rattle"]
fn locked_environment_requests() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let app = "bald-env";
    // The standalone library doesn't instantiate the function-pointer
    // load in the shared scheduler dependencies. Let the actual linker
    // supply the complete set of clients for layout specialization.
    let reports = root.join("report");
    let result = super::run("bald-wasm", &[app.into()], &["--release".into()], &reports);
    if !reports.join("probes.json").is_file() {
        result?;
        bail!("missing environment probes");
    }
    let read = |name: &str| -> Result<Value> { Ok(serde_json::from_slice(&fs::read(reports.join(name))?)?) };
    let report = read("report.json")?;
    let edit = &report["libraries"][app];
    ensure!(
        report["validated"] == true && edit["decision"] == "application subset",
        "missing closed projection {} {}",
        edit["diagnostic"],
        edit["candidates"]
    );
    let cuts = edit["candidates"].as_array().context("missing cuts")?;
    ensure!(cuts.len() == 1 && cuts[0]["reason"] == MUTATE_ENV, "unexpected cuts {cuts:?}");
    ensure!(report["libraries"]["crossbeam_utils"]["layout_validated"] == true, "unchecked atomic dispatch");
    let probes = read("probes.json")?;
    if let Err(error) = result {
        for (name, item) in probes.as_object().context("missing probes")? {
            if item["stage"] != "passed MIR" {
                eprintln!("{name} {item}");
            }
        }
        return Err(error);
    }
    let plan = read("plan.json")?;
    assert_eq!(probes[app]["stage"], "passed MIR");
    let label = &plan["packages"][app]["label"];
    let helper = read("command-probe.json")?;
    assert_eq!(helper["status"]["stage"], "passed MIR");
    eprintln!("environment {} {} {}", report["comparison"], label, helper["label"]);
    let (workspace, _) = crate::staging::workspace()?;
    let flags = ["--release", "--lib"].map(String::from);
    let sdk_name = SDK;
    let mut graph = graph::load(repo, &[sdk_name.into()], false, &flags)?;
    let labels: BTreeMap<String, String> = serde_json::from_value(report["labels"].clone())?;
    // Cargo metadata also includes workspace members without a target in
    // this build. Only the resolved dependency closure is part of the test.
    let selected = graph::closure(&graph, &[sdk_name.into()])?;
    graph.retain(|key, _| selected.contains(key));
    crate::script::collect(repo, &mut graph, &[sdk_name.into()], false, &flags)?;
    let sdk = graph.remove(sdk_name).context("missing SDK tool lookup")?;
    ensure!(
        sdk.deps == BTreeSet::from([app.into()]) && graph.keys().eq(labels.keys()),
        "different caller unit selection: {selected:?}"
    );
    for (name, package) in &graph {
        let unit = &report["expected_units"][ident(name)];
        ensure!(
            unit["package_id"] == package.package_id
                && unit["features"] == json!(package.features)
                && unit["profile"] == package.profile
                && unit["original_sha256"] == crate::emit::hash(&package.src)?,
            "different dependency in caller graph: {name}"
        );
    }
    let caller = "wire_client";
    let src = root.join(caller).join("src");
    fs::create_dir_all(&src)?;
    fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/reach/isolated.rs"), src.join("lib.rs"))?;
    let client = root.join("client.rs");
    fs::write(&client, format!("{}\nfn main() {{ run() }}\n", fs::read_to_string(src.join("lib.rs"))?))?;
    let order = graph::order(&graph);
    let mut projected = labels.clone();
    let variant = widths::client::specialize(&workspace, &graph, &order, &report, &mut projected, &client)?;
    ensure!(labels == projected, "isolated client needs an unprobed width");
    let mut graph = variant.as_ref().map_or(graph, |v| v.graph.clone());
    graph.insert(
        caller.into(),
        Package {
            src,
            edition: "2024".into(),
            deps: BTreeSet::from([app.into()]),
            profile: json!({"debug_assertions":false}),
            ..Default::default()
        },
    );
    // Keep both clients in one resolver. Replaying the projected
    // libraries also registers their generated dispatch modules.
    let reference = add_sdk(root, &mut graph, sdk)?;
    let resolver = crate::resolve::Resolver::new(&graph)?;
    super::client::replay_libraries(&workspace, &graph, &order, &report, &labels, &resolver)?;
    let (driver, _) = crate::emit::generate(&workspace, caller, &graph[caller], &labels, &resolver)?;
    eprintln!("wire client {driver}");
    let status = Command::new("python3")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("RATTLE_ROOT", &workspace)
        .args(["-B", "audit/isolated.py"])
        .arg(&reports)
        .arg(driver)
        .status()?;
    ensure!(status.success(), "isolated request comparison failed");
    run_sdk(&workspace, &reports, &graph, labels, &resolver, &reference)
}

const SDK: &str = "bald-pe-msvc-dirs";
const SDK_CLIENT: &str = "sdk_client";

fn add_sdk(root: &Path, graph: &mut Graph, sdk: Package) -> Result<std::path::PathBuf> {
    let name = SDK;
    let caller = SDK_CLIENT;
    let src = root.join(caller).join("src");
    fs::create_dir_all(&src)?;
    fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/reach/sdk_commands.rs"), src.join("lib.rs"))?;
    let reference = root.join("sdk-reference.json");
    crate::save_json(
        &reference,
        &json!({
            "package_id":sdk.package_id,
            "original_sha256":crate::emit::hash(&sdk.src)?,
            "features":sdk.features,
        }),
    )?;
    ensure!(graph.insert(name.into(), sdk).is_none(), "SDK already in the environment closure");
    graph.insert(
        caller.into(),
        Package {
            src,
            edition: "2024".into(),
            deps: BTreeSet::from([name.into()]),
            profile: json!({"debug_assertions":false}),
            ..Default::default()
        },
    );
    Ok(reference)
}

fn run_sdk(
    workspace: &Path,
    reports: &Path,
    graph: &Graph,
    mut labels: BTreeMap<String, String>,
    resolver: &crate::resolve::Resolver<'_>,
    reference: &Path,
) -> Result<()> {
    let name = SDK;
    let caller = SDK_CLIENT;
    let (library, _) = crate::emit::generate(workspace, name, &graph[name], &labels, resolver)?;
    labels.insert(name.into(), library.clone());
    let (client, _) = crate::emit::generate(workspace, caller, &graph[caller], &labels, resolver)?;
    eprintln!("SDK tool lookup {library} {client}");
    let status = Command::new("python3")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("RATTLE_ROOT", workspace)
        .args(["-B", "audit/sdk_commands.py"])
        .arg(reports)
        .arg(library)
        .arg(client)
        .arg(reference)
        .status()?;
    ensure!(status.success(), "SDK command comparison failed");
    Ok(())
}
