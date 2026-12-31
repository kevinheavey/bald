use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const SOURCE: &str = include_str!("../../fixtures/reach/equality_delegates.rs");
const CLIENT: &str = r#"fn main(){
    for left in ["", "a", "é", "π\0", "ab"]{
        for right in ["", "a", "é", "π\0", "ab"]{
            comparisons::check(left,right);
        }
    }
    println!("comparisons=300");
}"#;

#[test]
fn resolved_delegates_and_different_predicates() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = Package { src: dir.to_path_buf(), edition: "2024".into(), ..Default::default() };
    let path = dir.join("lib.rs");
    let check = |source: &str| -> Result<Vec<Value>> {
        fs::write(&path, source)?;
        let evidence = r.inspect("comparisons", &p, dir)?;
        apply(dir, dir, "comparisons", &p, &r, &evidence, &mut vec![])
    };
    let edits = check(SOURCE)?;
    assert_eq!(edits.iter().filter(|v| v["delegate"].is_string()).count(), 4);
    let changed = fs::read_to_string(&path)?;
    assert!(check(&changed)?.is_empty());
    let extra = "fn different(_: &Name, _: &str) -> bool {false}";
    let mismatch = SOURCE.replace("matches_name(self, *text)", "different(self, *text)");
    let extra_call = SOURCE.replace("matches_name(self, *text)", "matches_name(self, text.trim())");
    let tracked = SOURCE.replace("fn matches_name(", "#[track_caller] fn matches_name(");
    let alt = format!(
        "#[cfg(test)] use different as pick; #[cfg(not(test))] use matches_name as pick; {extra} {}",
        SOURCE.replace("matches_name(self, *text)", "pick(self, *text)")
    );
    for code in [format!("{extra}\n{mismatch}"), extra_call, tracked, alt] {
        assert_ne!(code, SOURCE);
        let reason = check(&code).unwrap_err().to_string();
        assert!(reason.contains("distinct") || reason.contains("differ in test mode"), "{reason}");
        assert_eq!(fs::read_to_string(&path)?, code);
    }
    Ok(())
}

#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn paired_operators_in_both_directions() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("input/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    let graph = Graph::from([("comparisons".into(), Package { src, edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&graph)?;
    let (workspace, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&workspace, "comparisons", &graph["comparisons"], &BTreeMap::new(), &r)?;
    let expected = b"comparisons=300\n";
    rust_graph_client(&graph, &r, "comparisons", CLIENT, expected)?;
    linked_client(&workspace, &label, CLIENT, expected, "cc_deps=[],", |_| Ok(()))
}
