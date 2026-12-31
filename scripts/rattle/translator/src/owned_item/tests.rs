use super::*;
use crate::{emit, graph::Graph};
const INPUT: &str = include_str!("../../fixtures/reach/owned_item.rs");

fn fixture(root: &Path, body: &str) -> Result<Graph> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), body)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    Ok(Graph::from([("own".to_owned(), p)]))
}

#[test]
fn keeps_aliases_and_distinct_test_sites() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = fixture(root, INPUT)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "own", &g["own"], &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|x| x["rule"] == "explicit ToOwned receiver").context("missing owned item")?;
    let sites = edit["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 6);
    assert_eq!(sites.iter().filter(|s| s["library"] == true).count(), 5);
    assert!(sites.iter().all(|s| s["test"] == true));
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    let file = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let after = fs::read_to_string(file)?;
    for expected in [
        "<::std::ffi::OsStr as CopyValue>::to_owned",
        "<::std::path::Path as std::borrow::ToOwned>::to_owned",
        "<str as ToOwned>::to_owned",
        "<[u8] as ToOwned>::to_owned",
        "<::std::ffi::CStr as CopyValue>::to_owned",
    ] {
        assert!(after.contains(expected), "{after}");
    }
    assert_eq!(fs::read_to_string(g["own"].src.join("lib.rs"))?, INPUT);
    Ok(())
}

#[test]
fn inserted_types_preserve_lint_scopes_across_closures() -> Result<()> {
    let source = r#"
use std::ffi::{OsStr, OsString};
pub fn names(text: Option<&str>, raw: Option<&OsStr>, bytes: Option<&[u8]>)
  -> (Option<String>, Option<OsString>, Option<Vec<u8>>, usize)
{
    let first = text.map(ToOwned::to_owned);
    let second = raw.map(ToOwned::to_owned);
    let third = bytes.map(ToOwned::to_owned);
    let last = text.map(<str as ToOwned>::to_owned);
    (first, second, third, last.map_or(0, |s| s.len()))
}
"#;
    let tmp = tempfile::tempdir()?;
    let graph = fixture(tmp.path(), source)?;
    let unit = &graph["own"];
    let resolver = Resolver::new(&graph)?;
    let rows = resolver.discover("own", unit, &unit.src)?;
    let edit = apply(&unit.src, "own", unit, &resolver, &rows)?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 3);
    let file = unit.src.join("lib.rs");
    let text = fs::read_to_string(&file)?;
    let pos = text.find("<str as").unwrap();
    // Only the inserted receiver itself can be used as an anchor.
    for requested in [vec![pos + 1], vec![pos, pos]] {
        let arg = crate::projection::inserted("--bald-owned-item", requested.into_iter().map(|p| (&file, p)))?;
        let error = resolver.body_fingerprints("own", unit, &unit.src, false, false, (0, &arg)).unwrap_err();
        assert!(format!("{error:#}").contains("inserted syntax"), "{error:#}");
    }
    Ok(())
}

#[test]
fn refuses_cfg_changes_repeated_sources_and_expansions() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path(), "")?;
    let p = &g["own"];
    let r = Resolver::new(&g)?;
    let trial = |body: &str| -> Result<Option<Value>> {
        fs::write(p.src.join("lib.rs"), body)?;
        let rows = r.discover("own", p, &p.src)?;
        if candidate(&rows) { apply(&p.src, "own", p, &r, &rows).map(Some) } else { Ok(None) }
    };
    let shadow = r#"
        trait ToOwned { fn to_owned(&self)->String; }
        impl ToOwned for str { fn to_owned(&self)->String { String::new() } }
        fn run(x:Option<&str>)->Option<String>{x.map(ToOwned::to_owned)}
    "#;
    assert!(trial(shadow)?.is_none());
    let typed = "fn run(x:Option<&str>)->Option<String>{x.map(<str as ToOwned>::to_owned)}";
    assert!(trial(typed)?.is_none());
    let sized = "fn run(x:Option<&u32>)->Option<u32>{x.map(ToOwned::to_owned)}";
    assert!(trial(sized)?.is_none());
    let plain = "fn run(x:Option<&str>)->Option<String>{x.map(ToOwned::to_owned)}";
    fs::write(p.src.join("twice.rs"), plain)?;
    let repeat = r#"#[path="twice.rs"] mod a;#[path="twice.rs"]mod b;"#;
    let feature = r#"
        #[cfg(test)] type Input=[u8];
        #[cfg(test)] type Destination=Vec<u8>;
        #[cfg(not(test))] type Input=str;
        #[cfg(not(test))] type Destination=String;
        fn f(x:Option<&Input>)->Option<Destination>{x.map(ToOwned::to_owned)}
    "#;
    let expanded = r#"macro_rules! f{()=>{ToOwned::to_owned}}fn run(x:Option<&str>)->Option<String>{x.map(f!())}"#;
    for (body, reason) in [(repeat, "ambiguous"), (feature, "resolves differently"), (expanded, "macro expansion")] {
        let err = trial(body).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires the stock Rattle library and Bazel"]
fn copy_borrows_without_losing_bytes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path(), INPUT)?;
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, edits) = emit::generate(&root, "own", &g["own"], &BTreeMap::new(), &r)?;
    ensure!(edits.iter().any(|e| e["rule"] == "explicit ToOwned receiver"), "missing owned items");
    let program = r#"
use std::ffi::{OsString,CStr};
use std::os::unix::ffi::OsStringExt;
use std::path::Path;
fn main(){
    assert!(own::program(None).is_none());
    assert!(own::path(None).is_none());
    assert!(own::text(None).is_none());
    assert!(own::bytes(None).is_none());
    assert!(own::nul(None).is_none());
    let text="star \u{2606}\0alpha";
    let got=own::text(Some(text)).unwrap();
    assert_eq!(got.as_bytes(),text.as_bytes());
    assert_ne!(got.as_ptr(),text.as_ptr());
    for i in 0..=255u8 {
        let data=vec![0xff,i,0,b'/',1];
        let copy=own::bytes(Some(&data)).unwrap();
        assert_eq!(copy,data);
        assert_ne!(copy.as_ptr(),data.as_ptr());
        let s=OsString::from_vec(data);
        let arg=own::program(Some(s.as_os_str())).unwrap();
        assert_eq!(arg.as_os_str().as_encoded_bytes(),s.as_os_str().as_encoded_bytes());
        let path=own::path(Some(Path::new(&s))).unwrap();
        assert_eq!(path.as_os_str().as_encoded_bytes(),s.as_os_str().as_encoded_bytes());
    }
    let input=CStr::from_bytes_with_nul(b"\xffx\0").unwrap();
    let c=own::nul(Some(input)).unwrap();
    assert_eq!(c.as_c_str().to_bytes_with_nul(),input.to_bytes_with_nul());
}
"#;
    crate::compare::fixture::rust_client(tmp.path(), &g["own"].src.join("lib.rs"), "own", program, b"")?;
    crate::compare::fixture::native_client(&root, &label, program, b"")
}
