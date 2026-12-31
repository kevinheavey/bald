use super::*;
use std::collections::BTreeMap;

fn output(root: &Path) -> Result<Output> {
    let dir = root.join("out");
    fs::create_dir(&dir)?;
    fs::write(dir.join("value.rs"), "pub const VALUE:u8 = 42;")?;
    fs::write(dir.join("words"), "hello")?;
    Ok(Output { dir, cfgs: vec![], env: BTreeMap::new(), archive: None })
}

#[test]
fn distinguishes_another_read_of_the_same_file_from_the_macro_call() -> Result<()> {
    let root = tempfile::tempdir()?;
    let src = root.path().join("src");
    fs::create_dir(&src)?;
    let p =
        Package { src: src.clone(), edition: "2024".into(), script: Some(output(root.path())?), ..Default::default() };
    let g = BTreeMap::new();
    let resolver = Resolver::new(&g)?;
    let file = src.join("lib.rs");
    let source = r#"
pub mod first { include!(concat!(env!("OUT_DIR"), "/value.rs")); }
pub mod second {
    macro_rules! inner { () => { include!(concat!(env!("OUT_DIR"), "/val", "ue.rs")); }; }
    inner!();
}
pub const SUM: u8 = first::VALUE + second::VALUE;
"#;
    fs::write(&file, source)?;
    let records = stage(&src, &p, "sample", &resolver)?;
    assert_eq!(records.len(), 2);
    assert_eq!(records[1]["macro"], "inner");
    assert_eq!(records[0]["sha256"], records[1]["sha256"]);
    let emitted = fs::read_to_string(&file)?;
    assert!(!emitted.contains("OUT_DIR"));
    assert_eq!(emitted.matches("pub const VALUE:u8 = 42;").count(), 2);
    for cfg in ["", "#[cfg(test)]"] {
        let shadowed = source.replace(
            "macro_rules! inner",
            &format!("{cfg} macro_rules! include {{ ($($t:tt)*)=>{{pub const VALUE:u8=5;}} }} macro_rules! inner"),
        );
        fs::write(&file, shadowed)?;
        let error = stage(&src, &p, "sample", &resolver).unwrap_err();
        let msg = format!("{error:#}");
        assert!(msg.contains("shadowed") || msg.contains("changes Rust expansion"), "{msg}");
    }
    Ok(())
}

#[test]
fn multiline_output_preserves_following_derived_methods_and_literal_bytes() -> Result<()> {
    let root = tempfile::tempdir()?;
    let src = root.path().join("src");
    fs::create_dir(&src)?;
    let out = output(root.path())?;
    let generated = "pub mod settings {\n    pub const TEXT: &str = \"one\n\n  two\";\n}\n\n\n";
    fs::write(out.dir.join("value.rs"), generated)?;
    let package = Package { src: src.clone(), edition: "2024".into(), script: Some(out), ..Default::default() };
    let file = src.join("lib.rs");
    let source = r#"
include!(concat!(env!("OUT_DIR"), "/value.rs"));
/// This comment follows a multi-line expansion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Record(pub u8);
impl Record {
    pub fn text(&self) -> &'static str { settings::TEXT }
}
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Another(pub Record);
"#;
    fs::write(&file, source)?;
    let graph = BTreeMap::new();
    let resolver = Resolver::new(&graph)?;
    let changes = stage(&src, &package, "sample", &resolver)?;
    assert_eq!(changes.len(), 1);
    let emitted = fs::read_to_string(&file)?;
    assert!(emitted.contains(generated));
    assert!(!emitted.contains("OUT_DIR"));

    // Whitespace is harmless between tokens, but line! observes the move.
    fs::write(&file, format!("{source}\n#[cfg(test)] pub fn position() -> u32 {{ line!() }}"))?;
    let error = stage(&src, &package, "sample", &resolver).unwrap_err();
    assert!(format!("{error:#}").contains("changes Rust expansion in test=true"), "{error:#}");
    Ok(())
}

#[test]
fn direct_string_calls_require_real_reads() -> Result<()> {
    let root = tempfile::tempdir()?;
    let src = root.path().join("src");
    fs::create_dir(&src)?;
    let p =
        Package { src: src.clone(), edition: "2024".into(), script: Some(output(root.path())?), ..Default::default() };
    let g = BTreeMap::new();
    let resolver = Resolver::new(&g)?;
    fs::write(src.join("words.txt"), "other")?;
    fs::create_dir(src.join("sub"))?;
    fs::write(src.join("sub/words"), "other")?;
    for (name, reply) in [("include_str", "literal"), ("concat", "words.txt"), ("env", "sub")] {
        let input = format!(
            r#"
macro_rules! {name} {{ ($($t:tt)*)=>{{"{reply}"}} }}
pub const TEXT:&str=include_str!(concat!(env!("OUT_DIR"),"/words"));
"#
        );
        fs::write(src.join("lib.rs"), input)?;
        resolver.check_lints("sample", &p, &src, false)?;
        let error = stage(&src, &p, "sample", &resolver).unwrap_err();
        let msg = format!("{error:#}");
        assert!(msg.contains("shadowed") || msg.contains("checking generated input paths"), "{name}: {msg}");
    }
    Ok(())
}

#[test]
fn generated_items_cannot_change_a_matcher_or_escape_their_transcriber() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let out = output(temp.path())?;
    let call = r#"include!(concat!(env!("OUT_DIR"),"/value.rs"));"#;
    for body in [
        "#[macro_export] macro_rules! m { () => { INPUT } }",
        "macro_rules! m { ($n:ident) => { INPUT } }",
        "macro_rules! m { () => { INPUT }; (more)=>{} }",
        "macro_rules! m { (INPUT) => {} }",
        "macro_rules! m { () => { wrap! { INPUT } } }",
        "macro_rules! m { () => { #[cfg(unix)] INPUT } }",
        "macro_rules! m { () => { mod hidden { INPUT } } }",
        "macro_rules! m { () => { macro_rules! n { () => { INPUT } } } }",
    ] {
        assert!(validate(&body.replace("INPUT", call), &out).is_err(), "{body}");
    }
    for expression in ["mod other;", "macro_rules! n { ($n:ident)=>{} }", "pub const K:u32 = line!();"] {
        fs::write(out.dir.join("value.rs"), expression)?;
        assert!(validate(&format!("macro_rules! outer {{ () => {{ {call} }} }}"), &out).is_err(), "{expression}");
    }
    Ok(())
}
