use super::*;
use crate::graph::Graph;
mod transfer;

fn project(p: &Package, r: &Resolver<'_>, source: &str) -> Result<Option<String>> {
    let Some(groups) = Conditions::collect(&syn::parse_file(source)?) else { return Ok(None) };
    let active = Conditions::resolve([&groups].into_iter(), "records", p, r)?;
    groups.project(source, &active)
}

#[test]
fn selected_declarations_use_both_compiler_modes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let mut p = Package {
        src: tmp.path().join("src"),
        edition: "2021".into(),
        features: vec!["reading".into()],
        ..Package::default()
    };
    fs::create_dir_all(&p.src)?;
    let code = r#"
#[cfg(all(unix,feature="reading"))]
use std::vec::Vec;
#[cfg(not(unix))]
use other::List;
pub trait Source {
    #[cfg(feature="reading")]
    #[cfg(any(unix,feature="alternate"))]
    fn bytes(&self)->Vec<u8>;
    #[cfg(feature="alternate")]
    fn other(&self);
}
#[cfg(all(test, feature="reading"))]
mod checks {
    #[cfg(feature="reading")]
    fn run() {}
    #[cfg(not(feature="reading"))]
    fn absent() {}
}
"#;
    let active = project(&p, &r, code)?.context("cannot select byte declarations")?;
    assert_eq!(active.lines().count(), code.lines().count());
    assert!(active.contains("use std::vec::Vec") && active.contains("fn bytes"));
    assert!(!active.contains("use other") && !active.contains("fn other") && !active.contains("fn absent"));
    assert_eq!(active.matches("#[cfg(").count(), 1);
    assert!(active.contains("#[cfg(test)]\nmod checks") && active.contains("fn run"));
    p.features = vec!["alternate".into()];
    let other = project(&p, &r, code)?.context("cannot change byte configuration")?;
    assert!(!other.contains("cfg(") && !other.contains("fn bytes") && other.contains("fn other"));
    assert!(!other.contains("fn run") && !other.contains("fn absent") && !other.contains("mod checks"));
    for unsupported in [
        "#[cfg(not(test))] fn ordinary() {}",
        "#[cfg_attr(test, inline)] fn marked() {}",
        "struct Flag { #[cfg(unix)] a:u8 }",
        "fn runtime() -> bool {cfg!(unix)}",
    ] {
        assert!(project(&p, &r, unsupported)?.is_none(), "{unsupported}");
    }
    Ok(())
}

#[test]
fn ungated_methods_are_unchanged_and_malformed_records_fail_closed() -> Result<()> {
    let text = "pub trait Storage { fn move_out(self)->Vec<u8> where Self:Sized; }";
    let ast = syn::parse_file(text)?;
    let groups = Conditions::collect(&ast).context("missing declarations")?;
    let active =
        Conditions::resolve([&groups].into_iter(), "storage", &Package::default(), &Resolver::new(&Graph::new())?)?;
    assert_eq!(groups.project(text, &active)?.as_deref(), Some(text));
    assert!(calls::file_pair(Path::new("."), "byte_transfer\tborrow\towner\n").is_err());
    Ok(())
}
