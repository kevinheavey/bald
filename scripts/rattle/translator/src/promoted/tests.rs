use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const LIB: &str = r#"
pub mod data{
    pub enum Datum { Empty, Owned(String) }
    impl Default for &Datum{
        fn default()->Self{
            const ABSENT: Datum=Datum::Empty;
            &ABSENT
        }
    }
}
pub enum Flag { Start, Stop }
pub fn begin()->&'static Flag{ const FIRST:Flag = Flag::Start; &FIRST }
pub fn related(x:u8)->u8{x.wrapping_mul(7)}
"#;
const MAIN: &str = r#"fn main(){
    let v:&defaults::data::Datum=Default::default();
    assert!(matches!(v,defaults::data::Datum::Empty));
    assert!(matches!(defaults::begin(),defaults::Flag::Start));
    println!("default {}",defaults::related(13));
}"#;

fn exercise(root: &Path, native: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("input/src");
    fs::create_dir_all(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, LIB)?;
    let graph = Graph::from([("defaults".into(), Package { src, edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "defaults", &graph["defaults"], &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|e| e["rule"] == "promoted enum borrow").context("missing promoted variant")?;
    assert_eq!(report["sites"].as_array().unwrap().len(), 2);
    let output = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(!output.contains("ABSENT") && output.contains("&Datum::Empty"));
    assert_eq!(output.len(), LIB.len());
    assert_eq!(fs::read_to_string(&file)?, LIB);
    if native {
        let expected = b"default 91\n";
        rust_graph_client(&graph, &r, "defaults", MAIN, expected)?;
        linked_client(root, &label, MAIN, expected, "cc_deps=[],", |_| Ok(()))?;
    }
    Ok(())
}
#[test]
fn variants_in_methods_and_functions() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn use_default_borrows() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}

#[test]
fn direct_paths_only() -> Result<()> {
    let text = "{ const Π: Χ = Χ::Ο;\n &Π }";
    let (out, name) = edit(text)?;
    assert_eq!(name, "Π");
    assert_eq!(out.len(), text.len());
    assert_eq!(out.find('\n'), text.find('\n'));
    assert_eq!(out.find("Χ::Ο"), text.find("Χ::Ο"));
    syn::parse_str::<syn::Block>(&out)?;
    for wrong in [
        "{const N:E=E::A;&M}",
        "{const N:E=E::A;&mut N}",
        "{const N:E=make();&N}",
        "{static N:E=E::A;&N}",
        "{const N:E=E::A;let _=N;&N}",
        "{#[cfg(test)] const N:E=E::A;&N}",
    ] {
        assert!(edit(wrong).is_err(), "{wrong}");
    }
    Ok(())
}

#[test]
fn inventory_and_promotion_must_match() -> Result<()> {
    let input = tempfile::tempdir()?;
    let file = input.path().join("lib.rs");
    fs::write(&file, LIB)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = Package { src: input.path().to_path_buf(), edition: "2024".into(), ..Default::default() };
    let initial = r.staged_mir("defaults", &p, &p.src, false)?;
    let rows = r.discover("defaults", &p, &p.src)?;
    apply(&p.src, "defaults", &p, &r, &rows)?;
    let updated = r.staged_mir("defaults", &p, &p.src, false)?;
    let keys = Keys::from([
        (("default".into(), "ABSENT".into(), "Empty".into()), 1),
        (("begin".into(), "FIRST".into(), "Start".into()), 1),
    ]);
    for broken in [
        updated.replace("_1 = Flag::Start;", "_1 = Flag::Stop;"),
        updated.replace("_0 = &_1;", "_0 = &_2;"),
        updated.replace("related", "different"),
    ] {
        assert_ne!(broken, updated);
        assert!(verify(&initial, &broken, keys.clone()).is_err());
    }
    fs::write(&file, format!("{LIB}#[cfg(test)] fn extra()->&'static Flag{{const X:Flag=Flag::Start;&X}}"))?;
    let now = r.discover("defaults", &p, &p.src)?;
    assert!(apply(&p.src, "defaults", &p, &r, &now).unwrap_err().to_string().contains("different promotions"));
    Ok(())
}

#[test]
fn allocation_numbers_can_change_but_not_their_meaning() -> Result<()> {
    let from = "        _1 = const {alloc832: &[u8; 4]};\nalloc832 (size: 4, align: 1) {\n    61 62 63 64\n}\n";
    let to = from.replace("alloc832", "alloc9");
    assert_eq!(verify(from, &to, Keys::new())?, 1);
    for bad in [to.replace("61 62", "62 61"), to.replacen("alloc9", "alloc10", 1), to.replace("&[u8; 4]", "&[i8; 4]")] {
        assert!(verify(from, &bad, Keys::new()).is_err(), "{bad}");
    }
    Ok(())
}
