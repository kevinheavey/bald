use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const PROVIDER: &str = include_str!("../../fixtures/reach/ref_flow_provider.rs");
const USER: &str = include_str!("../../fixtures/reach/ref_flow.rs");
const MAIN: &str = r#"fn main(){
    let mut total=tally::Total(2);
    assert_eq!(tally::add(&mut total,"ab",5),10);
    assert_eq!(tally::add(&mut total,"π\0",8),17);
    assert_eq!(tally::add(&mut total,"",0),10);
    assert_eq!(total.0,10);
    println!("checked");
}"#;

fn input(root: &Path) -> Result<Graph> {
    let mut graph = Graph::new();
    for (id, lib) in [("measure", PROVIDER), ("tally", USER)] {
        let src = root.join(id).join("src");
        fs::create_dir_all(&src)?;
        fs::write(src.join("lib.rs"), lib)?;
        let mut p = Package { src, edition: "2024".into(), ..Default::default() };
        if id == "tally" {
            p.deps.insert("measure".into());
        }
        graph.insert(id.into(), p);
    }
    Ok(graph)
}

fn exercise(root: &Path, native: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = input(d.path())?;
    let r = Resolver::new(&graph)?;
    let (provider, _) = emit::generate(root, "measure", &graph["measure"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("measure".to_owned(), provider)]);
    let (label, edits) = emit::generate(root, "tally", &graph["tally"], &labels, &r)?;
    let info =
        edits.iter().find(|e| e["rule"] == "borrow through a trait delegate").context("missing call translation")?;
    let sites = info["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 1);
    assert_eq!(sites[0]["dispatch"].as_array().unwrap().len(), 3);
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(text, USER.replace("pair(self, name,", "pair(self,&name,"));
    let expected = b"checked\n";
    rust_graph_client(&graph, &r, "tally", MAIN, expected)?;
    if native {
        linked_client(root, &label, MAIN, expected, "cc_deps=[],", |_| Ok(()))?;
    }
    Ok(())
}

#[test]
fn opaque_arguments() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn native_opaque_arguments() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}

#[test]
fn reject_type_and_address_observers_and_changes_to_existing_code() -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = input(d.path())?;
    let r = Resolver::new(&graph)?;
    let p = &graph["tally"];
    let file = p.src.join("lib.rs");
    let target = "measure::Weight::weight";
    let supplied = Providers::from([("measure".into(), BTreeSet::from([target.into()]))]);
    let inspect = || r.ref_flow("tally", p, &p.src, false);
    let rows = inspect()?;
    let sites = inventory(&p.src, &supplied, &rows)?;
    assert_eq!(sites.len(), 1);
    assert!(inventory(&p.src, &supplied, &rows.replace("::Weight", "::Other")).is_err());
    let mut mir = r.folded_mir("tally", p, &p.src, false)?;
    let call = sites.values().next().unwrap();
    let mut bad = mir.replace("::<str>", "::<[u8]>");
    assert!(expected(&mut bad, call).is_err());
    expected(&mut mir, call)?;
    edit(&p.src, &sites)?;
    let after = r.folded_mir("tally", p, &p.src, false)?;
    crate::mir_labels::compare(&mir, &after)?;
    let tampered = after.replacen(" = &_2;", " = &_1;", 1);
    assert_ne!(after, tampered);
    assert!(crate::mir_labels::compare(&mir, &tampered).is_err());
    for observation in [
        "core::hint::black_box(core::any::type_name::<K>());",
        "core::hint::black_box(core::mem::size_of::<&K>());",
        "core::hint::black_box(&name as *const _);",
        "core::hint::black_box(name.weight());",
        "core::hint::black_box(core::ptr::from_ref(name));",
    ] {
        let text = USER.replace("let amount", &format!("{observation} let amount"));
        fs::write(&file, &text)?;
        let rows = inspect()?;
        assert!(rows.contains("ref_flow_unknown\tdirect"), "{observation} accepted: {rows}");
        assert!(inventory(&p.src, &supplied, &rows).is_err());
        assert_eq!(fs::read_to_string(&file)?, text);
    }
    Ok(())
}

#[test]
fn provider_must_match_the_dependency() -> Result<()> {
    let d = tempfile::tempdir()?;
    let graph = input(d.path())?;
    let r = Resolver::new(&graph)?;
    let root = d.path().join("out");
    fs::create_dir(&root)?;
    let (label, _) = emit::generate(&root, "measure", &graph["measure"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("measure".to_owned(), label.clone())]);
    let p = &graph["tally"];
    let supported = providers(&root, p, &labels, &r)?;
    assert!(supported["measure"].contains("measure::Weight::weight"));
    let manifest = root.join(label.trim_start_matches("//")).join(crate::ref_delegates::MANIFEST);
    fs::write(&manifest, "{}")?;
    let failure = providers(&root, p, &labels, &r).unwrap_err();
    assert!(format!("{failure:#}").contains("modified measure package"), "{failure:#}");
    Ok(())
}
