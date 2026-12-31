use super::*;
use crate::graph::Graph;
fn stage(text: &str, env: &str) -> Result<(String, Value)> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("user").join("src");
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
    let (label, proof) = apply(root, &src, "app", &p, &r, &records)?;
    let dep = crate::support::dependency(root, src.parent().unwrap(), MANIFEST, NAME)?;
    assert_eq!(dep, Some(label.clone()));
    let dir = root.join(label.trim_start_matches("//"));
    assert!(fs::read_to_string(dir.join("BUILD.bazel"))?.contains("cc_deps = []"));
    assert_eq!(fs::read_to_string(dir.join("src/lib.rs"))?, SOURCE);
    fs::write(dir.join("src/lib.rs"), SOURCE.replace("*__errno_location()", "0"))?;
    assert!(crate::support::dependency(root, src.parent().unwrap(), MANIFEST, NAME).is_err());
    Ok((fs::read_to_string(file)?, proof))
}

#[test]
fn select_the_inherent_method_of_the_real_standard_library() -> Result<()> {
    let text = r#"#![deny(unused_imports)]
use std::io::Error as Last;
struct Other;
impl Other { fn last_os_error()->i32 { 9 } }
pub fn read()->(i32,Option<i32>) {
    (Other::last_os_error(),Last::last_os_error().raw_os_error())
}
pub fn inline_read()->std::io::Error { std::io::Error::last_os_error() }
"#;
    let (after, proof) = stage(text, "gnu")?;
    assert_eq!(proof["classification"], "foreign");
    assert_eq!(proof["rust_mir_sha256"].as_array().unwrap().len(), 2);
    assert_eq!(proof["support"]["export"]["version"], "GLIBC_2.2.5");
    assert!(after.contains("Other::last_os_error()"));
    assert_eq!(after.matches(CALL).count(), 2);
    assert!(!after.contains("as Last;"));
    Ok(())
}

#[test]
fn reject_an_ambiguous_or_unavailable_lookup() {
    let real = "pub fn get()->std::io::Error { std::io::Error::last_os_error() }";
    let changed = r#"
#[cfg(not(test))] use std::io::Error as Read;
#[cfg(test)] struct Read;
#[cfg(test)] impl Read {fn last_os_error()->std::io::Error {std::io::Error::from_raw_os_error(3)}}
pub fn read()->std::io::Error { Read::last_os_error() }
"#;
    for (s, env, why) in [
        (real.to_owned(), "musl", "GNU target"),
        (format!("{real}\nstruct rt_errno;"), "gnu", "collision"),
        ("fn get()->fn()->std::io::Error{std::io::Error::last_os_error}".into(), "gnu", "unsupported OS error"),
        (
            "macro_rules! read{()=>{std::io::Error::last_os_error()}}fn read()->std::io::Error{read!()}".into(),
            "gnu",
            "unsupported OS error",
        ),
        (changed.to_owned(), "gnu", "cfg(test)"),
    ] {
        let err = stage(&s, env).unwrap_err();
        assert!(format!("{err:#}").contains(why), "{err:#}");
    }
}
