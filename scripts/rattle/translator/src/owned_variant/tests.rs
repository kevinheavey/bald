use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const LIB: &str = include_str!("../../fixtures/reach/owned_variant.rs");
const MAIN: &str = r#"fn main(){
    for n in 0..48 {
        payloads::check((n%3) as u8);
    }
    println!("moves=16 fallbacks=32");
}"#;

fn exercise(root: &Path, client: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("input/src");
    fs::create_dir_all(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, LIB)?;
    let graph = Graph::from([("payloads".into(), Package { src, edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "payloads", &graph["payloads"], &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|e| e["rule"] == "guarded boxed variant").context("missing guarded variant")?;
    let sites = report["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 1);
    assert_eq!(sites[0]["fallback_uses"], 3);
    let path = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let output = fs::read_to_string(&path)?;
    assert!(output.contains("if let Kind::Owned(_) = &input.state.which"));
    assert!(output.contains("let Kind::Owned(value) = input.state.which else"));
    assert!(!output.contains("unreachable_unchecked"));
    assert_eq!(output.lines().count(), LIB.lines().count());
    assert_eq!(fs::read_to_string(&file)?, LIB);
    let expected = b"moves=16 fallbacks=32\n";
    rust_graph_client(&graph, &r, "payloads", MAIN, expected)?;
    if client {
        linked_client(root, &label, MAIN, expected, "cc_deps=[],", |_| Ok(()))?;
    }
    Ok(())
}
#[test]
fn move_in_one_branch() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn sibling_and_payload_drop_once() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}

#[test]
fn no_repeated_evaluation_or_location_changes() -> Result<()> {
    let code = "if let Input::Good(α) = e.state.kind {\n    α\n} else {\n    e.report(column!())\n}";
    let new = edit(code, "α")?;
    assert_eq!(new.lines().skip(1).collect::<Vec<_>>(), code.lines().skip(1).collect::<Vec<_>>());
    assert!(new.starts_with(
        "if let Input::Good(_) = &e.state.kind { let Input::Good(α) = e.state.kind else { ::core::unreachable!() };"
    ));
    for wrong in [
        "get().state.kind",
        "e.values[0].kind",
        "e.state().kind",
        "(*e).state.kind",
        "e /* inline */.state.kind",
        "e\n.state.kind",
    ] {
        assert!(edit(&code.replace("e.state.kind", wrong), "α").is_err(), "{wrong}");
    }
    for wrong in ["ref α", "mut α", "α @ _", "#[cfg(test)] α", "α, β"] {
        assert!(edit(&code.replace("Good(α)", &format!("Good({wrong})")), "α").is_err(), "{wrong}");
    }
    assert!(edit(&code.replace("{\n    α", "{ α"), "α").is_err());
    Ok(())
}

#[test]
fn require_an_owned_argument_and_the_same_projection() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let file = temp.path().join("lib.rs");
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = Package { src: temp.path().to_path_buf(), edition: "2024".into(), ..Default::default() };
    let discover = |s: &str| -> Result<_> {
        fs::write(&file, s)?;
        r.discover("boxes", &p, &p.src)
    };
    let head = r#"
#![allow(dead_code)]
struct Input{ state:Box<State>, other:Box<State> }
struct State{ kind:Kind }
enum Kind{ Value(String), No }
fn take(e:Input)->String{
    if let Kind::Value(s) = e.state.kind {
        s
    } else {
        drop(e);
        String::new()
    }
}
"#;
    for invalid in [
        head.replace("drop(e);", ""),
        head.replace("e:Input", "mut e:Input"),
        head.replace("e:Input", "arg:Input").replace("    if let", "    let e = arg; if let"),
        head.replace("String", "u32").replace("u32::new()", "0"),
        head.replace("Box<State>", "State"),
        head.replace("Value(s)", "Value(ref s)").replace("        s\n", "        s.to_string()\n"),
    ] {
        assert!(!candidate(&discover(&invalid)?), "{invalid}");
    }
    let rows = discover(head)?;
    assert!(candidate(&rows));
    apply(&p.src, "boxes", &p, &r, &rows)?;
    let modified = fs::read_to_string(&file)?;
    let mismatched = modified.replacen("&e.state.kind", "&e.other.kind", 1);
    assert_ne!(modified, mismatched);
    assert!(sites(&p.src, &discover(&mismatched)?, "guard")?.is_empty());
    let mixed = head.replace("fn take", "#[cfg(not(test))] fn take");
    let rows = discover(&mixed)?;
    assert!(apply(&p.src, "boxes", &p, &r, &rows).unwrap_err().to_string().contains("different boxed moves"));
    assert_eq!(fs::read_to_string(&file)?, mixed);
    Ok(())
}
