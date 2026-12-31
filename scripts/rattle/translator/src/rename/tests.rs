use super::*;
use crate::graph::Graph;

fn stage(text: &str, env: &str) -> Result<(String, Value)> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("user/src");
    fs::create_dir_all(&src)?;
    let file = src.join("lib.rs");
    fs::write(&file, text)?;
    let p = Package {
        edition: "2024".into(),
        target_env: Some(env.into()),
        src: root.join("original"),
        ..Default::default()
    };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let records = r.discover("app", &p, &src)?;
    if !candidate(&records) {
        return Ok((text.to_owned(), Value::Null));
    }
    let (label, proof) = apply(root, &src, "app", &p, &r, &records)?;
    let dep = crate::support::dependency(root, src.parent().unwrap(), MANIFEST, NAME)?;
    assert_eq!(dep, Some(label.clone()));
    let dir = root.join(label.trim_start_matches("//"));
    assert!(!fs::read_to_string(dir.join("BUILD.bazel"))?.contains("cc_deps"));
    for &(path, text) in FILES {
        assert_eq!(fs::read_to_string(dir.join(path))?, text);
        assert_eq!(proof["support"]["files_sha256"][path], digest_bytes(text.as_bytes()));
    }
    fs::write(dir.join("proofs/Lib.antt"), "")?;
    assert!(crate::support::dependency(root, src.parent().unwrap(), MANIFEST, NAME).is_err());
    Ok((fs::read_to_string(file)?, proof))
}

#[test]
fn direct_std_paths_and_aliases_preserve_the_resolved_calls() -> Result<()> {
    let input = r#"#![deny(unused_imports)]
use std::fs::rename as install;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
pub fn publish(a: &Path, b: PathBuf, x: &OsStr, y: OsString) -> std::io::Result<()> {
    install(a, &b)?;
    ::std::fs::rename(&b, a)?;
    std::fs::rename(x, y)?;
    std::fs::rename("old", "new".to_owned())
}
pub fn rename(_: &str, _: &str) -> u8 { 17 }
pub fn user() -> u8 { rename("old", "new") }
"#;
    let (after, proof) = stage(input, "gnu")?;
    assert_eq!(proof["classification"], "automatic");
    assert_eq!(proof["rust_mir_sha256"].as_array().unwrap().len(), 2);
    assert_eq!(proof["sites"][0]["arguments"], json!(["&str", "String"]));
    assert_eq!(proof["sites"][1]["arguments"], json!(["&OsStr", "OsString"]));
    assert_eq!(proof["sites"][3]["arguments"], json!(["&Path", "&PathBuf"]));
    assert!(after.contains(r#"{ rename("old", "new") }"#));
    assert!(!after.contains("install"));
    assert_eq!(after.matches(CALL).count(), 4);
    Ok(())
}

#[test]
fn retain_platform_selection_on_the_outer_call() -> Result<()> {
    let source = r#"pub fn publish(a: &std::path::Path, b: &std::path::Path) -> std::io::Result<()> {
    #[cfg(windows)]
    { std::fs::rename(b, a) }
    #[cfg(not(windows))]
    std::fs::rename(a, b)
}"#;
    let (after, proof) = stage(source, "gnu")?;
    assert_eq!(proof["sites"].as_array().unwrap().len(), 1);
    assert_eq!(after, source.replace("std::fs::rename(a, b)", "::rt_rename::rename(a, b)"));
    Ok(())
}

#[test]
fn leave_unrelated_renames_untouched() -> Result<()> {
    let local = r#"mod fs { pub fn rename(_: i32, _: i32) {} }
pub fn go() { fs::rename(1,2); }"#;
    assert_eq!(stage(local, "gnu")?, (local.into(), Value::Null));
    Ok(())
}

#[test]
fn decline_unchecked_rename_sites() {
    for (body, why) in [
        (r#"let f = std::fs::rename::<&str, &str>; let _ = f("a", "b");"#, "direct std::fs::rename"),
        (r#"macro_rules! go { () => { std::fs::rename("a", "b") } } let _ = go!();"#, "direct std::fs::rename"),
        (r#"let _ = std::fs::rename::<&str, &str>("a", "b");"#, "type arguments"),
        (r#"let _ = std::fs::/*keep*/rename("a", "b");"#, "commented"),
        (r#"let rt_rename = "a"; let _ = std::fs::rename(rt_rename, "b");"#, "name collision"),
        (r#"#[cfg(not(test))] let _ = std::fs::rename("a", "b");"#, "change under cfg(test)"),
        (
            r#"#[cfg(test)] let x = String::from("a"); #[cfg(not(test))] let x = "a"; let _ = std::fs::rename(x, "b");"#,
            "change under cfg(test)",
        ),
        (
            r#"struct Alias;
impl AsRef<std::path::Path> for Alias {
    fn as_ref(&self) -> &std::path::Path { std::path::Path::new("different") }
}
let _ = std::fs::rename(Alias, "b");"#,
            "direct std::fs::rename",
        ),
    ] {
        let source = format!("pub fn apply() {{ {body} }}");
        let error = stage(&source, "gnu").unwrap_err().to_string();
        assert!(error.contains(why), "{body} failed for {error}");
    }
    let source = r#"pub fn f() { let _ = std::fs::rename("a","b"); }"#;
    assert!(stage(source, "musl").unwrap_err().to_string().contains("GNU/Linux"));
}
