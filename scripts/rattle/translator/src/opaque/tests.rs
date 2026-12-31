use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
#[repr(transparent)]
struct Token(core::ffi::c_void);
fn nil()->*mut Token {core::ptr::null_mut()}
fn pass(x:*const Token)->*const Token{x}
pub fn empty()->bool{pass(nil()).is_null()}
"#;

#[test]
fn retain_pointer_identity_and_reject_value_uses() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("original/src");
    fs::create_dir_all(&src)?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let file = src.join("lib.rs");
    fs::write(&file, SOURCE)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let (label, edits) = emit::generate(root, "tokens", &p, &BTreeMap::new(), &r)?;
    let staged = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let expected = SOURCE.replace("core::ffi::c_void", "::core::mem::MaybeUninit<core::ffi::c_void>");
    assert_eq!(fs::read_to_string(staged)?, expected);
    let report = edits.iter().find(|c| c["rule"] == "opaque pointer tag storage").context("no tag edit")?;
    assert_eq!(report["sites"][0]["pointers"], 3);
    for bad in [
        "fn read(x:*mut Token){let _=unsafe{x.read()};}",
        "fn access(x:*mut Token){let _=unsafe{&(*x).0};}",
        "fn use_ctor(){let _=Token;}",
        "fn fill(x:core::ffi::c_void){let _=Token(x);}",
        "fn value(x:Token) {let _=x;}",
        "struct Outer(Option<Token>);",
        "fn observed()->usize{core::mem::size_of::<Token>()}",
    ] {
        fs::write(&file, format!("{SOURCE}{bad}\n"))?;
        assert!(!candidate(&r.discover("tokens", &p, &p.src)?), "accepted {bad}");
    }
    for rejected in [
        SOURCE.replace("struct Token", "pub struct Token"),
        SOURCE.replace("repr(transparent)", "repr(C)"),
        SOURCE.replace("core::ffi::c_void", "u8"),
    ] {
        fs::write(&file, &rejected)?;
        assert!(!candidate(&r.discover("tokens", &p, &p.src)?), "{rejected}");
    }
    fs::write(&file, format!("{SOURCE}#[cfg(test)] fn read(x:*mut Token){{let _=unsafe{{x.read()}};}}\n"))?;
    let facts = r.discover("tokens", &p, &p.src)?;
    let error = apply(&p.src, "tokens", &p, &r, &facts).unwrap_err();
    assert!(format!("{error:#}").contains("differ under cfg(test)"), "{error:#}");
    Ok(())
}

#[test]
fn only_constructor_headers_may_differ() -> Result<()> {
    let sites = Sites::from([("m::Tag".to_string(), Site { file: PathBuf::new(), start: 1, end: 2, uses: 1 })]);
    let before = "fn m::Tag(_1: core::ffi::c_void) -> m::Tag {\n    _0 = m::Tag(move _1);\n}\n".repeat(2);
    let after = before.replace("core::ffi::c_void", "core::mem::maybe_uninit::MaybeUninit<core::ffi::c_void>");
    compare(&before, &after, &sites)?;
    for drift in [before.clone(), after.replace("move", "copy"), after.replace("m::Tag", "Tag"), after.clone() + "\n"] {
        assert!(compare(&before, &drift, &sites).is_err());
    }
    assert!(compare(&before.repeat(2), &after.repeat(2), &sites).is_err());
    Ok(())
}
