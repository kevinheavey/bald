//! A private native dependency may keep more code than the scoped
//! application build. Its macro-free metadata must remain separate.
use super::*;

fn inputs(root: &Path) -> Result<Graph> {
    let mut graph = with_dependency(root)?;
    // Supply a real re-exported derive. Both builds must remove the
    // re-export and recheck the package without loading the host tool.
    let workspace = root.join("workspace");
    for (name, manifest, source) in [
        (
            "stamps",
            "[lib]\nproc-macro=true",
            r#"
extern crate proc_macro;
#[proc_macro_derive(Stamp)]
pub fn stamp(_:proc_macro::TokenStream) -> proc_macro::TokenStream { proc_macro::TokenStream::new() }
"#,
        ),
        (
            "utility",
            "[dependencies]\nstamps={path='../stamps'}",
            "pub use stamps::Stamp;\npub fn width() -> usize {32}\npub fn outside() -> u32 {1}\n",
        ),
    ] {
        let dir = workspace.join(name);
        fs::create_dir_all(dir.join("src"))?;
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='0.1.0'\nedition='2024'\n{manifest}\n"),
        )?;
        fs::write(dir.join("src/lib.rs"), source)?;
    }
    fs::write(workspace.join("Cargo.toml"), "[workspace]\nmembers=['stamps','utility']\nresolver='3'\n")?;
    ensure!(Command::new("cargo").current_dir(&workspace).args(["generate-lockfile", "--offline"]).status()?.success());
    let flags = ["--target-dir=target".to_owned(), "--release".to_owned()];
    let roots = ["utility".to_owned()];
    let mut locked = crate::graph::load(&workspace, &roots, false, &flags)?;
    crate::script::collect(&workspace, &mut locked, &roots, false, &flags)?;
    let mut unit = locked.remove("utility").unwrap();
    assert!(unit.blockers.is_empty(), "{:?}", unit.blockers);
    assert_eq!(unit.procedures.len(), 1);
    unit.cargo_source = Some(unit.src);
    unit.src = graph["utility"].src.clone();
    fs::write(unit.src.join("lib.rs"), "pub use stamps::Stamp;\npub fn width() -> usize {32}\n")?;
    graph.insert("utility".into(), unit);
    for (name, dep) in [("bridge", "utility"), ("downstream", "bridge")] {
        let src = root.join(name);
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), format!("pub fn width() -> usize {{ {dep}::width() }}\n"))?;
        graph.insert(
            name.into(),
            Package {
                src,
                deps: [dep.to_owned()].into(),
                package_id: format!("path+file:///{name}#0.1.0"),
                ..graph["transmit"].clone()
            },
        );
    }
    Ok(graph)
}

#[test]
fn native_metadata_preserves_materialized_dependents() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = inputs(root)?;
    let resolver = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    for key in ["utility", "bridge", "transmit", "downstream"] {
        let (label, edits) =
            emit::generate(root, key, &graph[key], &labels, &resolver).with_context(|| format!("generating {key}"))?;
        let dir = root.join(label.trim_start_matches("//"));
        if key == "utility" {
            assert!(edits.iter().any(|e| e["rule"] == "host derive import"));
            let source = fs::read_to_string(dir.join("src/lib.rs"))?;
            assert!(!source.contains("outside") && !source.contains("Stamp"));
        }
        if key == "transmit" {
            let source = fs::read_to_string(dir.join("cpu_dep/lib.rs"))?;
            assert!(source.contains("outside") && !source.contains("Stamp"));
        }
        labels.insert(key.to_owned(), label);
    }
    Ok(())
}
