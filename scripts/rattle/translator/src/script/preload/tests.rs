use super::*;

const ENTRY: &str = "#[macro_use] mod layout;\ndeclare!();\n";
const DEF: &str = r#"
macro_rules! declare {
    () => {
        pub mod options;
        #[cfg(test)] mod tests;
        pub fn from_option()->u8{ options::value() }
    };
}
"#;

fn run(definition: &str, root: &str) -> Result<(Vec<Value>, String, String)> {
    let t = tempfile::tempdir()?;
    let src = t.path().canonicalize()?;
    fs::write(src.join("lib.rs"), root)?;
    fs::write(src.join("layout.rs"), definition)?;
    fs::write(src.join("options.rs"), "pub fn value()->u8 { 11 }")?;
    fs::write(src.join("other.rs"), "pub fn value()->u8 { 12 }")?;
    fs::create_dir(src.join("tests"))?;
    fs::write(src.join("tests/mod.rs"), "#[test] fn works() { assert_eq!(super::from_option(),11); }")?;
    let g = BTreeMap::new();
    let p = Package { edition: "2024".into(), src: src.clone(), ..Default::default() };
    let r = Resolver::new(&g)?;
    let rows = stage(&src, "library", &p, &r)?;
    Ok((rows, fs::read_to_string(src.join("lib.rs"))?, fs::read_to_string(src.join("layout.rs"))?))
}

#[test]
fn preserves_module_origin_and_test_selection() -> Result<()> {
    let (rows, root, changed) = run(DEF, ENTRY)?;
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["macro"], "declare");
    assert_eq!(
        rows[0]["modules"],
        json!({"library":{"options":"options.rs"},"test":{"options":"options.rs","tests":"tests/mod.rs"}})
    );
    assert_eq!(root, ENTRY.replace("declare!()", "declare!(options, tests)"));
    assert!(changed.contains("pub mod $__bald_module_0;"));
    assert!(changed.contains("#[cfg(test)] mod $__bald_module_1;"));
    Ok(())
}

#[test]
fn refuse_module_shadowing_and_different_paths() {
    let other = DEF.replace("pub mod options;", r#"#[path="other.rs"] pub mod options;"#);
    let e = run(&other, ENTRY).unwrap_err();
    assert!(e.to_string().contains("unexpected file"), "{e:#}");
    let shadow =
        ENTRY.replace("declare!();", "#[cfg(test)] macro_rules! declare { () => { pub mod options; } } declare!();");
    let e = run(DEF, &shadow).unwrap_err();
    assert!(e.to_string().contains("unexpected definition"), "{e:#}");
}

#[test]
fn ignores_exported_rules_and_opaque_tokens() -> Result<()> {
    for original in [
        format!("#[macro_export]{DEF}"),
        DEF.replace("() =>", "($m:ident) =>"),
        "macro_rules! declare { () => { wrap!(mod options;); } }".into(),
    ] {
        let (rows, root, changed) = run(&original, ENTRY)?;
        assert!(rows.is_empty());
        assert_eq!(root, ENTRY);
        assert_eq!(changed, original);
    }
    Ok(())
}
