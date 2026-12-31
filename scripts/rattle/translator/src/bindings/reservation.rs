//! Real owner in isolation. Keep the entire module, its cfg and its
//! parent constant. No editing, replacements or call selection here.
use super::*;

#[test]
#[ignore = "locked Bald graph and stock Rattle toolchain"]
fn stage_mapping_owner() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).context("missing repo")?;
    let release = vec!["--release".to_owned()];
    let roots = vec!["bald-memory-advice".to_owned()];
    let mut g = crate::graph::load(repo, &roots, false, &release)?;
    let scripts = crate::script::collect(repo, &mut g, &roots, false, &release)?;
    ensure!(scripts["successful"] == true, "release build script capture failed");
    let system = g.remove("libc").context("missing C library")?;
    let production = &g["bald-memory-advice"];
    ensure!(
        production.deps.contains("libc")
            && production.blockers.is_empty()
            && production.features.is_empty()
            && system.blockers.is_empty()
            && system.external
            && !system.test
            && system.deps.is_empty(),
        "unexpected owner or platform graph"
    );
    let root = fs::read_to_string(production.src.join("lib.rs"))?;
    let scratch = tempfile::tempdir()?;
    let src = scratch.path().join("src");
    fs::create_dir(&src)?;
    let mut selected = String::new();
    for fragment in ["#[cfg(unix)]\npub mod reservation;", "#[cfg(any(unix, test))]\nconst HUGE: usize = 2 << 20;"] {
        ensure!(root.matches(fragment).count() == 1, "check owner module inputs");
        selected.push_str(fragment);
        selected.push('\n');
    }
    fs::write(src.join("lib.rs"), selected)?;
    fs::copy(production.src.join("reservation.rs"), src.join("reservation.rs"))?;
    let owner = Package {
        src,
        deps: BTreeSet::from(["libc".to_owned()]),
        profile: production.profile.clone(),
        target_env: production.target_env.clone(),
        target_features: production.target_features.clone(),
        edition: production.edition.clone(),
        ..Default::default()
    };
    let source = crate::emit::hash(&owner.src)?;
    let graph = Graph::from([("mem_owner".into(), owner), ("libc".into(), system)]);
    let output = scratch.path().join("reports");
    fs::create_dir(&output)?;
    let result = crate::translate(
        graph.clone(),
        graph.keys().cloned().collect(),
        &output,
        crate::Translation {
            action: "probe".to_owned(),
            roots: vec!["mem_owner".to_owned()],
            flags: release,
            driver: None,
            manual: BTreeMap::new(),
            comparison: Default::default(),
            registry_test: false,
            application: None,
            exports: None,
        },
    );
    let plan: Value = serde_json::from_slice(&fs::read(output.join("plan.json"))?)?;
    let platform = &plan["packages"]["libc"];
    let caller = &plan["packages"]["mem_owner"];
    if let Err(e) = result {
        bail!(
            "cannot stage mapping owner {e:#} {} {} {}",
            platform["binding_refusal"],
            caller["blockers"],
            fs::read_to_string(output.join("probes.json")).unwrap_or_default()
        );
    }
    let edits = caller["transformations"].as_array().context("missing edits")?;
    let coverage: Value = serde_json::from_slice(&fs::read(output.join("coverage.json"))?)?;
    ensure!(
        coverage["packages"]["mem_owner"]["stage"] == "passed MIR"
            && coverage["native_declarations"] == 1
            && platform["classification"] == STAGE
            && edits.len() == 1
            && edits[0]["rule"] == "cfg_select expression"
            && edits[0]["file"] == "reservation.rs"
            && edits[0]["arm"] == 0,
        "review mapping owner changes {edits:?}"
    );
    println!(
        "owner evidence {}",
        json!({"original_sha256":source,"package_id":production.package_id,
        "owner":caller["label"],"provider":platform["label"],"selection":edits[0]})
    );
    Ok(())
}
