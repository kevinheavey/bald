//! Exercise the archive selected by the locked application. Neither
//! reference may silently fall back to the system malloc.
use super::*;

#[test]
#[ignore = "requires Bald's release build, C toolchain, Rattle, Bazel and the cached standard library"]
fn allocator_override_and_heap_ownership() -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "mold_mimalloc_sys";
    let roots = ["bald".into()];
    let flags = ["--release".into(), "--bin".into(), "bald".into()];
    let mut graph = graph::load(repo, &roots, false, &flags)?;
    let selected = graph::closure(&graph, &[name.to_owned()])?;
    let dev = graph[name].dev_names.clone();
    graph.retain(|key, _| selected.contains(key) || dev.contains(&graph::ident(key)));
    let scripts = collect(repo, &mut graph, &roots, false, &flags)?;
    ensure!(scripts["successful"] == true && graph[name].blockers.is_empty(), "missing allocator inputs");
    let resolver = Resolver::new(&graph)?;
    let (root, tools) = crate::staging::workspace()?;
    let mut labels = BTreeMap::new();
    let order = graph::order(&graph).into_iter().filter(|x| selected.contains(x)).collect::<Vec<_>>();
    for key in &order {
        let (label, _) = crate::emit::generate(&root, key, &graph[key], &labels, &resolver)?;
        labels.insert(key.clone(), label);
    }
    let label = &labels[name];
    let dir = root.join(label.trim_start_matches("//"));
    let spec: Value = serde_json::from_slice(&fs::read(dir.join("native.json"))?)?;
    assert_eq!(spec["sha256"], crate::reports::digest(&dir.join("native.a"))?);
    assert_eq!(spec["retention"]["slot"]["symbol"], "mi_malloc");
    let hooks = &spec["inventory"]["startup"]["arrays"];
    assert_eq!(hooks[".init_array"][0]["function"], "mi_process_attach");
    assert_eq!(hooks[".fini_array"][0]["function"], "mi_process_detach");
    let checks = spec["type_checks"].as_object().unwrap();
    assert_eq!(checks.len(), 96);
    assert!(checks.values().all(|v| v["source"] == "C DWARF and Rust"));
    assert_eq!(checks.values().filter(|v| v["enum_inputs"].is_object()).count(), 6);
    for (func, option, number) in [
        ("mi_option_set_default", "mi_option_arena_eager_commit", 4),
        ("mi_option_get", "mi_option_arena_reserve", 23),
        ("mi_option_set", "mi_option_arena_reserve", 23),
    ] {
        let variants = checks[func]["enum_inputs"]["0"]["variants"].as_array().unwrap();
        assert!(variants.contains(&json!([option, number])));
    }
    let out = tempfile::tempdir()?;
    crate::probe::run(&root, &tools, &graph, &order, &labels, out.path())?;
    let main = include_str!("../../../../fixtures/reach/allocator.rs");
    let expected = b"allocator override ok\n";
    crate::compare::fixture::rust_graph_client(&graph, &resolver, name, main, expected)?;
    crate::compare::fixture::linked_client(&root, label, main, expected, "cc_deps=[],", |path| {
        lifecycle::linked_slot(path, &spec)
    })?;
    Ok(())
}
