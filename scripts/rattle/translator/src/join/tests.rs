use super::*;
use crate::{emit, graph::Graph};

const PROVIDER: &str = r#"
#![forbid(unsafe_code)]
#![deny(unused_imports)]
use std::borrow::Cow as View;

pub fn borrowed(v: &[&[u8]], sep: u8) -> Vec<u8> {
    v.join(&sep)
}
pub fn owned(v: &Vec<Vec<u8>>, sep: &u8) -> Vec<u8> {
    v.join(sep)
}
pub fn mixed(v: Vec<View<'_,[u8]>>, order: &mut u8) -> Vec<u8> {
    { *order = 1; v }.join({ assert_eq!(*order, 1); *order = 2; &0xffu8 })
}
"#;

const DRIVER: &str = r#"
use std::borrow::Cow;
fn check(actual: Vec<u8>, expected: &[u8]) {
    assert_eq!(actual.len(), actual.capacity());
    assert_eq!(&actual[..], expected);
}
fn main() {
    check(pieces::borrowed(&[], 0), b"");
    check(pieces::borrowed(&[b""], 0), b"");
    check(pieces::borrowed(&[b"", b"", b""], b':'), b"::");
    check(pieces::borrowed(&[b"\xff", b"A", b""], 0), b"\xff\0A\0");
    let parts = vec![vec![], vec![1u8, 0], vec![2u8, 3]];
    check(pieces::owned(&parts, &b'\n'), b"\n\x01\0\n\x02\x03");
    assert_eq!(parts[1][1], 0u8);
    let raw = [1u8, 2];
    let views = vec![Cow::Borrowed(&raw[..]), Cow::Owned(vec![0]), Cow::Borrowed(&raw[..0])];
    let mut order = 0;
    check(pieces::mixed(views, &mut order), b"\x01\x02\xff\0\xff");
    assert_eq!(order, 2);
    let mut large = Vec::new();
    for _ in 0..1024 {
        large.push(&raw[..]);
    }
    let out = pieces::borrowed(&large, 200);
    assert_eq!(out.len(), 3071);
    assert_eq!(out.capacity(), 3071);
    for i in 0..1024 {
        assert_eq!(out[i*3], 1u8);
        assert_eq!(out[i*3+1], 2u8);
        if i < 1023 { assert_eq!(out[i*3+2], 200u8); }
    }
    println!("joined {} bytes", out.len());
}
"#;

fn fixture(root: &Path) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), PROVIDER)?;
    Ok(Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    })
}

#[test]
fn only_resolved_byte_joins_on_standard_views() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let p = fixture(root)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(root, "pieces", &p, &BTreeMap::new(), &r)?;
    let edit = changes.iter().find(|e| e["rule"] == "byte joins").context("missing byte joins")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 3);
    let pkg = root.join(label.trim_start_matches("//"));
    assert_eq!(fs::read_to_string(pkg.join("src/lib.rs"))?, PROVIDER.replace(".join(", ".__jb(") + TRAIT);
    let libs = crate::support::libraries(root, &pkg)?;
    assert_eq!(libs.len(), 1);
    assert_eq!(libs[0].name, NAME);
    fs::write(root.join(libs[0].label.trim_start_matches("//")).join("src/lib.rs"), SOURCE.to_owned() + "\n")?;
    assert!(crate::support::libraries(root, &pkg).is_err());
    Ok(())
}

#[test]
fn keep_user_methods_unstable_borrows_nonbyte_joins_and_other_separators() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let p = fixture(root)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let other = r#"
        struct Other;
        impl Other {
            fn join(&self, _: &u8) -> Vec<u8> { vec![21] }
        }
        struct Part(core::cell::Cell<bool>);
        impl std::borrow::Borrow<[u8]> for Part {
            fn borrow(&self) -> &[u8] { if self.0.replace(true) { b"" } else { b"abc" } }
        }
        pub fn calls(s:&[Vec<u8>], t:&[&str], u:&[Vec<u16>]) {
            let _ = Other.join(&0);
            let _ = s.join(&[0u8][..]);
            let _ = t.join(" ");
            let _ = u.join(&0u16);
            let _ = vec![Part(core::cell::Cell::new(false))].join(&0u8);
        }
    "#;
    fs::write(p.src.join("lib.rs"), other)?;
    let (label, changes) = emit::generate(root, "other", &p, &BTreeMap::new(), &r)?;
    let pkg = root.join(label.trim_start_matches("//"));
    assert_eq!(fs::read_to_string(pkg.join("src/lib.rs"))?, other);
    assert!(!changes.iter().any(|c| c["rule"] == "byte joins"));
    assert!(crate::support::libraries(root, &pkg)?.is_empty());
    Ok(())
}

#[test]
fn refuse_ambiguous_edits() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let p = fixture(root)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for (extra, msg) in [
        ("mod rt_join {}", "collision"),
        ("pub fn __jb() {}", "collision"),
        ("#[cfg(test)] fn more(v:&[Vec<u8>])->Vec<u8>{v.join(&0)}", "cfg(test)"),
        ("fn raw(v:&[Vec<u8>])->Vec<u8>{v.r#join(&0)}", "syntax"),
    ] {
        fs::write(p.src.join("lib.rs"), format!("{PROVIDER}\n{extra}"))?;
        let err = emit::generate(root, "pieces", &p, &BTreeMap::new(), &r).unwrap_err();
        assert!(format!("{err:#}").contains(msg), "{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn executes_all_three_forms_and_preserves_exact_capacity() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = fixture(tmp.path())?;
    let (label, _) = emit::generate(&root, "pieces", &p, &BTreeMap::new(), &r)?;
    let driver = tmp.path().join("client.rs");
    fs::write(&driver, DRIVER)?;
    crate::compare::run_units(&root, &[("pieces".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)
}
