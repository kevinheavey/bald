//! A provider module can be exposed inside a checked application only.
//! Keep one direct user, one relay and both good and bad indirect users.
use super::tests::package;
use super::*;

#[test]
fn public_modules_require_a_closed_and_rechecked_graph() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let provider = package(
        root,
        "platform_bits",
        r#"
        mod sys {
            unsafe extern "C" {pub fn getpid()->i32;pub fn getppid()->i32;pub fn _exit(status:i32)->!;}
            pub const UNIT:i32=7;
            #[inline] pub fn this_process()->i32 {unsafe{getpid()}}
            pub extern "C" fn parent_process()->i32 {unsafe{getppid()}}
            pub fn arbitrary()->i32 {8}
        }
        pub use sys::*;
    "#,
        true,
    )?;
    let mut graph = Graph::from([("platform_bits".to_string(), provider)]);
    for (name, dep, src) in [
        ("middle", "platform_bits", "pub use platform_bits as api; pub fn pid()->i32{api::this_process()+api::UNIT}"),
        ("relay", "middle", "pub use middle::api as kernel; pub fn pid()->i32{middle::pid()}"),
        (
            "client",
            "relay",
            "pub fn result()->i32{unsafe{relay::kernel::getppid()+relay::kernel::UNIT}}
            #[cfg(test)] pub fn stop(code:i32)->!{unsafe{relay::kernel::_exit(code)}}
            #[cfg(test)] pub fn current()->i32{relay::kernel::this_process()}",
        ),
        ("unwitnessed", "relay", "pub fn other()->i32{relay::kernel::parent_process()}"),
        ("unknown", "relay", "pub fn other()->i32{relay::kernel::arbitrary()}"),
        ("hidden", "unknown", "pub fn via()->i32{unknown::other()}"),
        (
            "test_only",
            "middle",
            "pub fn f()->i32{middle::pid()} #[cfg(test)] fn other()->i32{middle::api::arbitrary()}",
        ),
        ("pointer", "middle", "pub fn f()->usize{middle::api::getpid as usize}"),
    ] {
        let mut p = package(root, name, src, false)?;
        p.deps = BTreeSet::from([dep.into()]);
        graph.insert(name.to_owned(), p);
    }
    let mut units = serde_json::Map::new();
    for (name, p) in &mut graph {
        p.package_id = format!("sample-{name}");
        units.insert(name.clone(), json!({"package_id":p.package_id}));
    }
    let scope = json!({"validated":true,"application":"program","scope":"selected application only",
        "expected_units":units,"target":crate::graph::TARGET});
    let order = crate::graph::order(&graph);
    let r = Resolver::new(&graph)?;
    let project = |scope| project_in(root, &graph, &order, &r, "platform_bits", scope);
    let err = project(None).err().context("accepted an unbounded public API")?;
    assert!(format!("{err:#}").contains("public re-export"), "{err:#}");
    let mut invalid = scope.clone();
    invalid["validated"] = false.into();
    assert!(project(Some(&invalid)).is_err());
    let mut p = project(Some(&scope))?.context("missing module")?;
    assert_eq!(p.facades, BTreeSet::from(["middle".to_owned()]));
    let extended = &p.report["bindings"]["forwarded_consumers"]["client"];
    assert_eq!(extended["via"], json!(["relay"]), "{}", p.report);
    assert_eq!(extended["uses"], json!(["UNIT", "_exit", "getpid", "getppid", "this_process"]));
    assert!(extended["library"]["mir_sha256"].is_string() && extended["test"]["mir_sha256"].is_string());
    assert_eq!(p.report["bindings"]["consumers"]["middle"]["uses"], json!(["UNIT", "getpid", "this_process"]));
    let items = &p.report["bindings"]["declarations"];
    assert_eq!(items["this_process"]["inline"]["forwarded_symbol"], "getpid");
    assert!(items["getpid"]["symbol"].is_object());
    // The relay may use an already checked wrapper. Seeing the underlying
    // C declaration alone does not authorize a new wrapper through a relay.
    assert!(items.get("parent_process").is_none());
    let missing = &p.report["forwarded_refusals"]["unwitnessed"];
    assert!(missing.as_str().is_some_and(|reason| reason.contains("requires a direct witness")), "{missing}");
    assert!(p.report["forwarded_refusals"]["unknown"].is_string());
    let modules = &p.report["bindings"]["consumers"]["middle"]["provider_modules"];
    assert_eq!(modules["library"], json!([{"name":"api","module":""}]));
    assert_eq!(modules["application"], "program");
    let mut labels = BTreeMap::from([("platform_bits".into(), p.label.clone())]);
    for (name, q) in &graph {
        if name == "platform_bits" {
            continue;
        }
        let stage = tempfile::tempdir_in(root)?;
        crate::emit::copy(&q.src, &stage.path().join("src"))?;
        labels.insert(name.clone(), crate::emit::publish(root, name, stage)?);
    }
    let rejected = p.review(root, &graph, &order, &labels, &r, "platform_bits")?;
    let mut keys = rejected.keys().map(String::as_str).collect::<Vec<_>>();
    keys.sort_unstable();
    assert_eq!(keys, ["pointer", "test_only", "unknown", "unwitnessed"], "{rejected:?}");
    assert_eq!(p.downstream.keys().map(String::as_str).collect::<Vec<_>>(), ["client", "middle", "relay"]);
    let mut edits = BTreeMap::new();
    for (n, v) in &p.downstream {
        edits.insert(n.clone(), vec![v.clone()]);
    }
    assert!(p.verify(root, &graph, &labels, &edits, &r, "platform_bits").is_err());
    labels.retain(|name, _| name == "platform_bits" || p.downstream.contains_key(name));
    p.verify(root, &graph, &labels, &edits, &r, "platform_bits")?;
    let mut changed = edits.clone();
    changed.get_mut("relay").unwrap()[0]["test"]["mir_sha256"] = "bad".into();
    assert!(p.verify(root, &graph, &labels, &changed, &r, "platform_bits").is_err());
    fs::write(graph["client"].src.join("lib.rs"), "pub fn result()->i32{0}")?;
    assert!(p.verify(root, &graph, &labels, &edits, &r, "platform_bits").is_err());
    Ok(())
}

#[test]
#[ignore = "locked GNU/Linux dependency graph"]
fn observe_calls_through_the_process_lifetime_dependency() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).context("missing repo")?;
    let release = vec!["--release".to_owned()];
    let name = "bald-process-lifetime";
    let roots = vec![name.to_owned()];
    let mut graph = crate::graph::load(repo, &roots, false, &release)?;
    let scripts = crate::script::collect(repo, &mut graph, &roots, false, &release)?;
    ensure!(scripts["successful"] == true, "incomplete build inputs");
    let r = Resolver::new(&graph)?;
    let p = &graph[name];
    assert!(p.deps.contains("nix") && !p.deps.contains("libc"));
    let direct = r.binding_uses("nix", &graph["nix"], "libc", false)?;
    assert!(direct.contains("provider-module\t\tlibc\n"));
    for test in [false, true] {
        let all = r.through_uses(name, p, "libc", test)?;
        assert!(all.contains("\traise\ti32\ti32\n"), "{all}");
        assert!(all.contains("\tsignal\t"), "{all}");
        assert!(all.contains("\t_exit\ti32\t!\n"), "{all}");
        assert!(!all.lines().any(|line| line.starts_with("unsupported\t")), "{all}");
        assert!(all.contains("complete\tlibc\n"));
    }
    Ok(())
}

#[test]
#[ignore = "locked Bald GNU/Linux configuration, native C metadata and Rattle"]
fn replay_the_full_release_system_api() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).context("missing repo")?;
    let release = vec!["--release".to_owned()];
    // Select the same dependency features that the linker requests
    // while keeping this test independent of the complete link.
    let roots = [
        "bald-process-lifetime",
        "bald-jobserver-unix",
        "bald-exiting",
        "bald-memory-advice",
        "bald-output-patch-write",
        "bald-output-retain-sparse",
        "bald-last-level-cache",
        "bald-timing",
    ]
    .map(str::to_owned);
    let mut graph = crate::graph::load(repo, &roots, false, &release)?;
    let scripts = crate::script::collect(repo, &mut graph, &roots, false, &release)?;
    ensure!(scripts["successful"] == true, "incomplete build inputs");
    let selected = crate::graph::closure(&graph, &["bald-process-lifetime".to_owned(), "memmap2".to_owned()])?;
    graph.retain(|name, _| selected.contains(name));
    let p = &graph["nix"];
    assert_eq!(
        p.features,
        ["event", "feature", "fs", "poll", "process", "resource", "sched", "signal", "time", "uio", "user", "zerocopy"]
    );
    let provider = "libc";
    let system = &graph[provider];
    assert_eq!(system.features, ["default", "extra_traits", "std"]);
    let r = Resolver::new(&graph)?;
    let order = crate::graph::order(&graph);
    let (root, tools) = crate::staging::workspace()?;
    // A closed test fixture consisting of the selected real libraries.
    // No declaration may depend on which consumer was visited first.
    let units = graph
        .iter()
        .map(|(name, p)| (ident(name), json!({"package_id":p.package_id})))
        .collect::<serde_json::Map<_, _>>();
    let scope = json!({"validated":true,"application":"system_fixture","scope":"selected application only",
        "expected_units":units,"target":crate::graph::TARGET});
    let surface = project_in(&root, &graph, &order, &r, provider, Some(&scope))?.context("missing C provider")?;
    assert_eq!(surface.allowed, BTreeSet::from(["nix".into(), "memmap2".into()]), "{:?}", surface.refused);
    assert_eq!(surface.stage, PARTIAL);
    let manifest = &surface.report["bindings"];
    let caller = &manifest["forwarded_consumers"]["bald-process-lifetime"];
    assert_eq!(caller["via"], json!(["nix"]), "{:?}", surface.report["forwarded_refusals"]);
    assert!(caller["uses"].as_array().unwrap().iter().any(|n| n == "_exit"));
    assert!(manifest["declarations"]["_exit"]["item"].as_str().unwrap().contains("-> !;"));
    let used = &manifest["consumers"]["nix"];
    let imports = &used["exports"];
    assert_eq!(imports["library"].as_array().unwrap().len(), 10);
    assert_eq!(imports["library"], imports["test"]);
    let modules = &used["provider_modules"];
    assert_eq!(modules["library"], json!([{"name":"libc","module":""}]));
    assert_eq!(modules["library"], modules["test"]);
    assert_eq!(used["checks"]["mir_sha256"].as_array().unwrap().len(), 2);
    assert_eq!(surface.packed, BTreeSet::from(["nix".into()]));
    assert_eq!(surface.facades, BTreeSet::from(["nix".into()]));
    assert!(surface.specializations.is_some());
    let traits = manifest["declarations"]
        .as_object()
        .unwrap()
        .values()
        .filter_map(|d| d["inline"]["record_traits"].as_object())
        .flatten();
    let (mut derived, mut manual) = (0, 0);
    for (_, item) in traits {
        if item["rule"] == "derive" {
            derived += 1;
        } else {
            manual += 1;
        }
    }
    assert_eq!((derived, manual), (110, 10));
    let output = tempfile::tempdir()?;
    let labels = BTreeMap::from([(provider.to_owned(), surface.label.clone())]);
    let probe = crate::probe::run(&root, &tools, &graph, &[provider.to_owned()], &labels, output.path());
    let result: Value = serde_json::from_slice(&fs::read(output.path().join("probes.json"))?)?;
    assert_eq!(result[provider]["stage"], PARTIAL, "{result}");
    assert_eq!(result[provider]["mir"], true);
    probe?;
    let mut bindings = BTreeMap::from([(provider.to_owned(), surface)]);
    let inputs = crate::emit::Inputs { contracts: None, bindings: &bindings };
    let mut labels = labels;
    let mut edits = BTreeMap::new();
    for unit in &order {
        if unit == provider {
            continue;
        }
        let mut notes = vec![];
        let (label, changes) =
            crate::emit::generate_checked(&root, unit, &graph[unit], &labels, &r, inputs, &mut notes)
                .with_context(|| format!("generate {unit} {notes:?}"))?;
        labels.insert(unit.clone(), label);
        edits.insert(unit.clone(), changes);
    }
    let report = &edits["nix"];
    for rule in ["C callback object lifetimes", "C callback enum derives", "C callback addresses", CALL_RULE] {
        assert_eq!(report.iter().filter(|e| e["rule"] == rule).count(), 1, "{rule}");
    }
    let callbacks = report.iter().find(|e| e["rule"] == "C callback object lifetimes").unwrap();
    let sites = callbacks["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 1);
    assert_eq!(sites[0]["before"]["owner"], "sched::sched_linux_like::clone");
    assert_eq!(sites[0]["before"]["declared"], sites[0]["after"]);
    let surface = bindings.get_mut(provider).unwrap();
    let refused = surface.review(&root, &graph, &order, &labels, &r, provider)?;
    assert!(refused.is_empty(), "{refused:?}");
    assert!(surface.downstream.contains_key("bald-process-lifetime"));
    for (name, evidence) in &surface.downstream {
        edits.get_mut(name).context("missing re-export consumer changes")?.push(evidence.clone());
    }
    surface.verify(&root, &graph, &labels, &edits, &r, provider)?;
    let out = tempfile::tempdir()?;
    let ran = crate::probe::run(&root, &tools, &graph, &order, &labels, out.path());
    let all: Value = serde_json::from_slice(&fs::read(out.path().join("probes.json"))?)?;
    assert_eq!(all[provider]["stage"], PARTIAL);
    assert_eq!(all[provider]["mir"], true);
    for name in order.iter().filter(|s| s.as_str() != provider) {
        assert_eq!(all[name]["stage"], "passed MIR", "{name} {all:#}");
    }
    ran?;
    const CLIENT: &str = include_str!("../../fixtures/reach/system_paths.rs");
    crate::compare::fixture::rust_graph_client(&graph, &r, "nix", CLIENT, b"ok\n")?;
    crate::compare::fixture::native_c_client(&root, &labels["nix"], CLIENT, b"ok\n")
}

#[test]
fn projected_reexports_keep_locked_test_helpers_and_fresh_provider_metadata() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nresolver='3'\nmembers=['platform_bits','middle','fixture','client']\n",
    )?;
    for (name, manifest, source) in [
        (
            "platform_bits",
            "",
            "unsafe extern \"C\"{pub fn getpid()->i32;pub fn getppid()->i32;} pub fn unrelated()->i32{7}",
        ),
        (
            "middle",
            "[dependencies]\nplatform_bits={path='../platform_bits'}",
            "pub use platform_bits as api;pub fn pid()->i32{unsafe{api::getpid()}}",
        ),
        ("fixture", "[dependencies]\nmiddle={path='../middle'}", "pub fn value()->i32{middle::pid()}"),
        (
            "client",
            "[dependencies]\nmiddle={path='../middle'}\n[dev-dependencies]\nfixture={path='../fixture'}",
            "pub fn pid()->i32{middle::pid()} #[test] fn t(){assert!(fixture::value()>0);assert!(unsafe{middle::api::getppid()}>0);}",
        ),
    ] {
        package(root, name, source, false)?;
        fs::write(
            root.join(name).join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{manifest}\n"),
        )?;
    }
    ensure!(
        std::process::Command::new("cargo")
            .current_dir(root)
            .args(["generate-lockfile", "--offline"])
            .status()?
            .success()
    );
    let mut graph = crate::graph::load(root, &["client".into()], false, &["--release".into()])?;
    let provider = "platform_bits";
    graph.get_mut(provider).unwrap().external = true;
    let order = crate::graph::order(&graph);
    let r = Resolver::new(&graph)?;
    let units =
        graph.iter().map(|(k, p)| (ident(k), json!({"package_id":p.package_id}))).collect::<serde_json::Map<_, _>>();
    let scope = json!({"validated":true,"application":"program","scope":"selected application only",
        "expected_units":units,"target":crate::graph::TARGET});
    let mut p = project_in(root, &graph, &order, &r, provider, Some(&scope))?.context("missing C bindings")?;
    let proof = &p.report["bindings"]["forwarded_consumers"]["client"];
    assert_eq!(proof["uses"], json!(["getppid"]), "{}", p.report["forwarded_refusals"]);
    let evidence = r.test_evidence(&graph["client"])?.context("missing locked test evidence")?;
    assert!(evidence["supplemental_test_dependencies"]["fixture"]["shared"].is_object());
    assert_eq!(proof["test"]["test_inputs_sha256"], digest_bytes(&serde_json::to_vec(&evidence)?));
    assert!(proof["library"].get("test_inputs_sha256").is_none());
    let mut labels = BTreeMap::from([(provider.to_owned(), p.label.clone())]);
    for name in ["middle", "client"] {
        let stage = tempfile::tempdir_in(root)?;
        crate::emit::copy(&graph[name].src, &stage.path().join("src"))?;
        labels.insert(name.into(), crate::emit::publish(root, name, stage)?);
    }
    let refused = p.review(root, &graph, &order, &labels, &r, provider)?;
    assert!(refused.is_empty(), "{refused:?}");
    let edits = p.downstream.iter().map(|(name, v)| (name.clone(), vec![v.clone()])).collect();
    p.verify(root, &graph, &labels, &edits, &r, provider)?;
    let inputs = root.join("fixture/src/lib.rs");
    fs::write(inputs, "pub fn value()->i32{9}")?;
    assert!(p.verify(root, &graph, &labels, &edits, &r, provider).is_err());
    let rejected = p.review(root, &graph, &order, &labels, &r, provider)?;
    assert!(rejected["client"].contains("changed source"), "{rejected:?}");
    Ok(())
}
