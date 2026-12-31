use super::*;
use crate::graph::Graph;
const EXAMPLE: &str = r#"#![deny(unused_imports, unfulfilled_lint_expectations)]
use std::path::PrefixComponent as Lead;
pub fn disk(p: Lead<'_>) -> Option<u8> {
    use std::path::Prefix;
    match p.kind() {
        Prefix::Disk(c) | Prefix::VerbatimDisk(c) => Some(c),
        _ => None,
    }
}
"#;

fn stage(source: &str) -> Result<Option<(String, Value)>> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("translated/src");
    fs::create_dir_all(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, source)?;
    let p = Package {
        edition: "2024".into(),
        target_env: Some("gnu".into()),
        src: root.join("original"),
        ..Default::default()
    };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let records = r.discover("case", &p, &src)?;
    if !candidate(&records) {
        return Ok(None);
    }
    let (label, check) = apply(root, &src, "case", &p, &r, &records)?;
    let staged = src.parent().unwrap();
    assert_eq!(crate::support::dependency(root, staged, MANIFEST, NAME)?, Some(label.clone()));
    let dep = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    assert_eq!(fs::read_to_string(&dep)?, SOURCE);
    fs::write(dep, SOURCE.replace("to_ascii_uppercase", "to_ascii_lowercase"))?;
    assert!(crate::support::dependency(root, staged, MANIFEST, NAME).is_err());
    Ok(Some((fs::read_to_string(file)?, check)))
}

#[test]
fn matches_keep_their_dispatch_and_pattern_bodies() -> Result<()> {
    let more = EXAMPLE.split_once("pub fn disk").unwrap().1;
    let source = format!("{EXAMPLE}\npub fn second{more}");
    let (out, report) = stage(&source)?.context("missing path prefix rewrite")?;
    assert_eq!(out, source.replace("use std::path::Prefix;", IMPORT));
    assert_eq!(report["calls"], 2);
    assert_eq!(report["sites"].as_array().unwrap().len(), 2);
    assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
    Ok(())
}

#[test]
fn unrelated_kinds_are_untouched() -> Result<()> {
    let fake = r#"
pub enum Prefix { Disk(u8), Other }
pub struct Lead;
impl Lead { pub fn kind(&self)->Prefix { Prefix::Other } }
pub fn disk(p:Lead)->u8 {use crate::Prefix;match p.kind(){Prefix::Disk(c)=>c,_=>0}}
"#;
    assert!(stage(fake)?.is_none());
    let foreign = r#"
pub struct Custom;
impl Custom { pub fn kind(&self)->std::path::Prefix<'static>{ std::path::Prefix::Disk(b'C') } }
pub fn disk(p:Custom)->u8 {use std::path::Prefix;match p.kind(){Prefix::Disk(c)=>c,_=>0}}
"#;
    assert!(stage(foreign)?.is_none());
    Ok(())
}

#[test]
fn reject_observable_or_ambiguous_imports() {
    for (input, error) in [
        (EXAMPLE.replace("pub fn disk", "#[cfg(not(test))] pub fn disk").replace("#![deny", "#![allow"), "cfg(test)"),
        (EXAMPLE.replace("match p.kind()", "let a=p.kind(); match a"), "block-local"),
        (EXAMPLE.replace("match p.kind()", "let _=stringify!(Prefix::Disk); match p.kind()"), "block-local"),
        (EXAMPLE.replace("match p.kind()", "let _=Prefix::Disk(b'B'); match p.kind()"), "block-local"),
        (EXAMPLE.replace("match p.kind()", "let _=column!(); match p.kind()"), "location"),
        (format!("{EXAMPLE}struct rt_prefix;"), "collision"),
    ] {
        let err = stage(&input).unwrap_err();
        assert!(format!("{err:#}").contains(error), "{err:#}");
    }
}
