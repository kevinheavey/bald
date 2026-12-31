use super::*;
use crate::{
    compare::fixture::{linked_client, rust_graph_client},
    emit,
    graph::Graph,
};

const LIB: &str = include_str!("../../fixtures/reach/enum_views.rs");
const CLIENT: &str = r#"fn main(){
    for copied in [false,true]{
        borrowings::check("".as_bytes(),copied,true);
        borrowings::check("π\0cake".as_bytes(),copied,true);
        borrowings::check(&[0xe2u8,0x82,0xac],copied,true);
        borrowings::check(&[0x80u8,0xff],copied,false);
    }
    println!("eight inputs");
}"#;

fn package(src: &Path) -> Package {
    Package { src: src.into(), edition: "2024".into(), ..Default::default() }
}

fn exercise(root: &Path, client: bool) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("input/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), LIB)?;
    let graph = Graph::from([("borrowings".into(), package(&src))]);
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "borrowings", &graph["borrowings"], &BTreeMap::new(), &r)?;
    let op = edits
        .iter()
        .find(|m| m["rule"] == "two borrowed enum variants")
        .context("missing borrowed enum translation")?;
    let calls = op["calls"].as_array().unwrap();
    assert_eq!(calls.len(), 2);
    assert!(calls.iter().all(|entry| entry["size"] == 24 && entry["alignment"] == 8));
    let out = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let text = fs::read_to_string(&out)?;
    assert_eq!(text.matches("fn select<").count(), 1);
    assert_eq!(text.matches("fn deref(").count(), 2);
    assert_eq!(text.matches("scratch.extend_from_slice").count(), 1);
    assert!(text.contains("::<&'static str, _>") && text.contains("::<&'static [u8], _>"));
    assert!(text.contains("P::Borrow<'x>") && !text.contains("unsafe"));
    assert_eq!(fs::read_to_string(src.join("lib.rs"))?, LIB);
    let expected = b"eight inputs\n";
    rust_graph_client(&graph, &r, "borrowings", CLIENT, expected)?;
    if client {
        linked_client(root, &label, CLIENT, expected, "cc_deps=[],", |_| Ok(()))?;
    }
    Ok(())
}
#[test]
fn same_generic_producer() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires Rattle and Bazel for the unproved client"]
fn both_lifetimes_and_invalid_utf8() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    exercise(&root, true)
}

#[test]
fn shortening_is_preserved_and_changes_are_detected() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path();
    let file = src.join("lib.rs");
    fs::write(&file, LIB)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let id = "views";
    let p = package(src);
    let rows = r.discover(id, &p, src)?;
    let plan = inventory(src, &rows, "plain")?;
    let (text, expected, names) = source::edit(LIB, &plan)?;
    let before = r.staged_mir(id, &p, src, false)?;
    fs::write(&file, &text)?;
    let after = r.staged_mir(id, &p, src, false)?;
    check::verify(&before, &after, &plan, &names)?;
    let actual = r.discover(id, &p, src)?;
    assert_eq!(inventory(src, &actual, "lifted")?, expected);
    let fake = actual.replacen("size: Size(24 bytes)", "size: Size(16 bytes)", 1);
    assert_ne!(inventory(src, &fake, "lifted")?, expected);
    for broken in [
        after.replacen(" as Scratch)", " as Input)", 1),
        after.replacen("::select::<'_, &str,", "::select::<'_, &[u8],", 1),
        after.replacen("StorageDead", "StorageLive", 1),
    ] {
        assert_ne!(broken, after);
        assert!(check::verify(&before, &broken, &plan, &names).is_err());
    }
    for leaf in TYPES {
        for original in [true, false] {
            let aty = |a: &str, b: &str| {
                if original { format!("Piece<'{a},'{b},{leaf}>") } else { format!("Piece<&'{a} {leaf},&'{b} {leaf}>") }
            };
            let control =
                format!("\nfn shorten<'a:'s,'b:'s,'s>(value:{})->{}{{value}}\n", aty("a", "b"), aty("s", "s"));
            fs::write(&file, format!("{}{control}", if original { LIB } else { &text }))?;
            r.staged_mir(id, &p, src, false)?;
        }
    }
    Ok(())
}

#[test]
fn exclude_observable_and_inconsistent_families() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let src = temp.path();
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let p = package(src);
    let file = src.join("lib.rs");
    let id = "cases";
    fs::write(&file, LIB)?;
    let rows = r.discover(id, &p, src)?;
    let plan = inventory(src, &rows, "plain")?;
    for source in [
        format!("{LIB}\nstruct {TRAIT};"),
        LIB.replace("Scratch(&'work Value)", "Scratch(&'input Value)"),
        LIB.replace("Piece::Input(a) => a,", "Piece::Input(a) => other(a),"),
        LIB.replace("Result<&'x P, u8>", "Result<&'static P, u8>"),
    ] {
        assert_ne!(LIB, source);
        assert!(source::edit(&source, &plan).is_err());
    }
    fs::write(&file, LIB.replace("enum Piece<", "pub enum Piece<"))?;
    assert!(!candidate(&r.discover(id, &p, src)?));
    let observed = LIB.replace("self.calls += 1;", "let _ = core::any::type_name::<P>(); self.calls += 1;");
    fs::write(&file, &observed)?;
    let records = r.discover(id, &p, src)?;
    let error = apply(src, id, &p, &r, &records).unwrap_err().to_string();
    assert!(error.contains("type identity"), "{error}");
    Ok(())
}
