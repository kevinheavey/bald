use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const LIB: &str = include_str!("../../fixtures/reach/ref_delegates.rs");
const CLIENT: &str = r#"use readout::{Observe,Mark};
fn count<T:Observe>(t:T)->usize{t.count(11usize)}
fn add<T:Mark>(t:T,c:&mut usize){*t.increment(c)+=2;}
fn main(){
    let mut c=1usize;
    for s in ["","π\0","abcd"]{
        assert_eq!(count(s),11+s.len());
        add(s,&mut c);
    }
    assert_eq!(c,14);
    let bytes=[9u8,4,7,2];
    let view:&[u8]=&bytes;
    assert_eq!(count(view),23);
    assert_eq!(count(&view[0..0]),11);
    assert_eq!(count(&bytes[0]),20);
    println!("borrowed values");
}"#;

fn package(src: &Path) -> Package {
    Package { src: src.into(), edition: "2024".into(), ..Default::default() }
}

fn exercise(root: &Path, client: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("input/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), LIB)?;
    let graph = Graph::from([("readout".into(), package(&src))]);
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "readout", &graph["readout"], &BTreeMap::new(), &r)?;
    let op = edits.iter().find(|m| m["rule"] == "shared reference delegates").context("missing reference delegates")?;
    assert_eq!(op["implementations"].as_array().unwrap().len(), 4);
    let out = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let info: Value = serde_json::from_slice(&fs::read(root.join(label.trim_start_matches("//")).join(MANIFEST))?)?;
    assert_eq!(info["unit"], "readout");
    assert_eq!(info["delegates"], op["implementations"]);
    let text = fs::read_to_string(&out)?;
    assert!(text.contains("impl<'input> Observe for &'input str"));
    assert!(text.contains("impl<'input, T> Observe for &'input [T] where T: Observe"));
    assert!(text.contains("impl Mark for &str"));
    assert!(text.contains("impl Permit for &str"));
    assert_eq!(text.matches("?Sized").count(), 3);
    assert_eq!(text.matches("#[inline]").count(), 3);
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, LIB);
    let expected = b"borrowed values\n";
    rust_graph_client(&graph, &r, "readout", CLIENT, expected)?;
    if client {
        linked_client(root, &label, CLIENT, expected, "cc_deps=[],", |_| Ok(()))?;
    }
    Ok(())
}
#[test]
fn generic_and_concrete_delegates() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn dispatch_text_slice_and_sized_receiver() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}
const SMALL: &str = r#"
pub trait Size { fn read(&self) -> usize; }
impl Size for str { fn read(&self) -> usize { self.len()+9 } }
impl<T: Size + ?Sized> Size for &T {
    fn read(&self) -> usize { (**self).read() }
}
"#;

#[test]
fn reject_different_dispatch_and_incomplete_evidence() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path();
    let path = src.join("lib.rs");
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = package(src);
    let id = "reference_cases";
    // An inherent method wins only after specialization. It has the
    // right type and even the same spelling but different behavior.
    let shadow = SMALL.replace("read", "len").replace("self.len()+9", "41");
    fs::write(&path, &shadow)?;
    let rows = r.discover(id, &p, src)?;
    let failure = prepare(src, id, &p, &r, &rows).err().context("accepted inherent method capture")?;
    assert!(format!("{failure:#}").contains("missing or different concrete"), "{failure:#}");
    assert_eq!(fs::read_to_string(&path)?, shadow);
    fs::write(&path, SMALL)?;
    let sites = inventory(src, &r.discover(id, &p, src)?)?;
    let mut expected = Expected::new();
    let f = source::edit(&sites.values().collect::<Vec<_>>(), SMALL.to_owned(), &mut expected)?;
    let old = r.staged_mir(id, &p, src, false)?;
    fs::write(&path, &f.control)?;
    let response = r.ref_delegates(id, &p, src, false)?;
    verify(src, &sites, &expected, &old, &response)?;
    for altered in [
        response.replacen("ref_match\t", "extra_match\t", 1),
        response.replacen("ref-delegates-complete\n", "", 1),
        response.replacen("ref-delegates-complete\n", "ref-delegates-complete\nextra\n", 1),
        response.replacen("\tstr\t", "\tslice\t", 1),
    ] {
        assert_ne!(response, altered);
        assert!(verify(src, &sites, &expected, &old, &altered).is_err());
    }
    fs::write(&path, SMALL)?;
    let plan = prepare(src, id, &p, &r, &r.discover(id, &p, src)?)?.context("missing check")?;
    assert_eq!(fs::read_to_string(&path)?, SMALL);
    fs::write(&path, format!("{SMALL}\n// another edit"))?;
    assert!(plan.finish().is_err());
    assert!(!fs::read_to_string(path)?.contains("impl Size for &str"));
    Ok(())
}

#[test]
fn skip_unrelated_and_non_delegating_impls() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path();
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = package(src);
    for input in [
        SMALL.replace("(**self).read()", "(**self).read()+1"),
        SMALL.replace("(**self).read()", "let answer=(**self).read();answer"),
        SMALL.replace("Size + ?Sized", "Size"),
        SMALL.replace("Size + ?Sized", "Size + ?Sized + Send"),
        SMALL.replace("impl Size for str", "impl Size for String"),
        SMALL.replace("fn read", "#[track_caller] fn read"),
        SMALL.replace("impl Size for str", "impl<T: Size+Copy> Size for [T]"),
    ] {
        fs::write(src.join("lib.rs"), input)?;
        let rows = r.discover("reference_cases", &p, src)?;
        assert!(inventory(src, &rows)?.is_empty());
    }
    Ok(())
}
