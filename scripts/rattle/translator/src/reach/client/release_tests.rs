//! Exercise four real release clients that share a projected dependency
//! graph. The command client runs itself as a child. No process executes
//! before the focused application comparison and all MIR checks succeed.
use super::*;
use crate::compare::fixture::{native_c_client, rust_graph_client};

const STRIDES: &str = "bald-macho-chain-encoding";
const ISOLATE: &str = "bald-link-isolate";
const WORKERS: &str = "bald-thread-reservoir";
const RUNNER: &str = "isolated_link_client";

fn check_sites(root: &Path, labels: &BTreeMap<String, String>, plan: &Value) -> Result<()> {
    let folder = |name: &str| root.join(labels[name].trim_start_matches("//"));
    let constants = json_file(&folder(STRIDES), "boolean.json")?;
    assert_eq!(constants["bald_macho_chain_encoding::Stride::END"]["bits"], "0");
    let changes = plan["packages"][WORKERS]["transformations"].as_array().context("missing worker adaptations")?;
    let store = changes.iter().find(|v| v["rule"] == "shared callback storage").context("missing callback check")?;
    assert_eq!(store["requires_review"], true);
    let edits = store["sites"].as_array().context("no callback inventory")?;
    assert_eq!(edits.len(), 3);
    for kind in ["field", "call", "store"] {
        assert_eq!(edits.iter().filter(|e| e["operation"] == kind && e["field"] == "Parts.f").count(), 1);
    }
    let helper = json_file(&folder(ISOLATE), crate::command::MANIFEST)?;
    let env = json_file(&folder("bald-env"), crate::command::MANIFEST)?;
    assert_eq!(helper["classification"], "foreign");
    assert_eq!(helper["library"], env["library"]);
    assert!(plan["packages"][ISOLATE]["transformations"].as_array().unwrap().contains(&helper));
    let sites = helper["sites"].as_array().context("missing command sites")?;
    for action in ["pass", "success", "code", "display"] {
        assert_eq!(sites.iter().filter(|s| s["wait"] == action).count(), 1, "{action}");
    }
    assert!(sites.iter().any(|s| s["mapper"] == "with_kind" && s["unit"] == "bald_error"));
    Ok(())
}

#[test]
#[ignore = "locked Bald application build, Rattle, Bazel, and four unproved native clients"]
fn check_chained_strides_isolated_links_and_workers() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let output = tmp.path().join("capture");
    let targets = [STRIDES, ISOLATE, WORKERS, allocator_tests::PROVIDER].map(str::to_owned);
    super::super::run("bald", &targets, &["--release".into()], &output)?;
    let report = json_file(&output, "report.json")?;
    let probes = json_file(&output, "probes.json")?;
    let plan = json_file(&output, "plan.json")?;
    assert_eq!(report["validated"], true);
    let flags: Vec<String> = serde_json::from_value(report["flags"].clone())?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = ["bald".to_owned()];
    let mut graph = graph::reach(repo, &roots, &flags)?.0;
    let mut labels: BTreeMap<String, String> = serde_json::from_value(report["labels"].clone())?;
    let selected = graph::closure(&graph, &targets)?;
    assert!(selected.iter().eq(labels.keys()));
    let (root, tools) = staging::workspace()?;
    check_sites(&root, &labels, &plan)?;
    let extra = subset::test_labels(&graph, &plan, &probes, &report["labels"], &selected)?;
    graph.retain(|k, _| selected.contains(k) || extra.contains_key(k));
    let scripts = script::collect(repo, &mut graph, &roots, false, &flags)?;
    ensure!(scripts["successful"] == true, "missing Cargo build inputs");
    for (name, label) in labels.iter().chain(&extra) {
        let p = &graph[name];
        let id = ident(name);
        let unit = &report["expected_units"][&id];
        verify_source(unit, &p.src)?;
        assert_eq!(unit["features"], json!(p.features));
        assert_eq!(unit["profile"], p.profile);
        assert_eq!(unit["package_id"], p.package_id);
        assert_eq!(unit["build_inputs"], script::build_inputs(p)?);
        let dir = root.join(label.trim_start_matches("//"));
        assert_eq!(*label, format!("//bald_translated/{}/{id}", emit::hash(&dir)?));
        if name == "libc" {
            assert_eq!(probes[name]["stage"], crate::bindings::PARTIAL);
            assert_eq!(probes[name]["mir"], true);
            assert_eq!(probes[name]["label"], label.as_str());
        } else {
            assert_eq!(probes[name]["stage"], "passed MIR", "{name}");
        }
    }
    let order = graph::order(&graph).into_iter().filter(|key| selected.contains(key)).collect::<Vec<_>>();
    assert_eq!(order.len(), selected.len());
    allocator_tests::check(&graph, &labels)?;
    let driver = tmp.path().join("main.rs");
    let encoding = include_str!("../../../fixtures/reach/chain_encoding.rs");
    fs::write(&driver, encoding)?;
    let captured = labels.clone();
    let variant = widths::client::specialize(&root, &graph, &order, &report, &mut labels, &driver)?;
    assert_eq!(labels, captured);
    let mut inputs = variant.as_ref().context("missing width witness")?.graph.clone();

    let workers = include_str!("../../../fixtures/reach/thread_reservoir.rs");
    fs::write(&driver, workers)?;
    let third = widths::client::specialize(&root, &graph, &order, &report, &mut labels, &driver)?;
    assert_eq!(labels, captured);
    assert!(third.is_some());

    let src = tmp.path().join("client");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), include_str!("../../../fixtures/reach/isolated_link.rs"))?;
    let package = graph::Package {
        src,
        edition: "2024".into(),
        profile: graph[ISOLATE].profile.clone(),
        deps: [ISOLATE, "bald-link-api", "bald-env"].map(str::to_owned).into_iter().collect(),
        ..Default::default()
    };
    graph.insert(RUNNER.into(), package.clone());
    inputs.insert(RUNNER.into(), package);
    let r = resolve::Resolver::new(&inputs)?;
    let mut replay_labels = labels.clone();
    replay_labels.extend(extra);
    // Rebuild the Rust overlays needed for the additional generated
    // library and recheck the constant witnesses. The worker client
    // calls its freshly translated library directly. Its C providers
    // must retain the bindings emitted by the full closure check.
    let required = graph::closure(&inputs, &[RUNNER.to_owned(), STRIDES.to_owned()])?;
    let providers = order.iter().filter(|n| n.as_str() != "libc" && required.contains(*n)).cloned().collect::<Vec<_>>();
    replay_libraries(&root, &inputs, &providers, &report, &replay_labels, &r)?;
    let (label, _) = emit::generate(&root, RUNNER, &inputs[RUNNER], &replay_labels, &r)?;
    labels.insert(RUNNER.into(), label);
    let mut full = order;
    full.push(RUNNER.to_owned());
    let caller = "fn main(){isolated_link_client::run()}";
    fs::write(&driver, caller)?;
    let before = labels.clone();
    let second = widths::client::specialize(&root, &graph, &full, &report, &mut labels, &driver)?;
    assert_eq!(before, labels);
    assert!(second.is_some());
    let probed = tmp.path().join("client-probes");
    fs::create_dir(&probed)?;
    crate::probe::run(&root, &tools, &inputs, &full, &labels, &probed)?;
    graph.retain(|key, _| labels.contains_key(key));
    let rust = resolve::Resolver::new(&graph)?;
    let outcomes=b"ok\ndiagnostic invalid-input\npanic internal-invariant\nmissing environment\ninvalid environment\nconflict environment\n";
    for (name, client, expected) in [
        (STRIDES, encoding, b"chained strides=6144\n".as_slice()),
        (RUNNER, caller, outcomes.as_slice()),
        (WORKERS, workers, b"serial=5 concurrent=256 worker=ok\n".as_slice()),
    ] {
        rust_graph_client(&graph, &rust, name, client, expected)?;
        native_c_client(&root, &labels[name], client, expected)?;
    }
    Ok(())
}
