use super::*;
use crate::{emit, graph, resolve::Resolver, script};
use std::fs;

#[test]
fn host_tool_reexport_and_layout_checks() -> Result<()> {
    fixture(false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn derived_client_runs_in_rattle() -> Result<()> {
    fixture(true)
}

fn fixture(staged: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    fs::write(
        root.join("Cargo.toml"),
        r#"
[workspace]
members=["tool","marker","example"]
resolver="3"
"#,
    )?;
    for (name, deps, source) in [
        (
            "tool",
            "[lib]\nproc-macro=true",
            r#"
use proc_macro::TokenStream;
#[proc_macro_derive(Stamp)]
pub fn generate(input: TokenStream) -> TokenStream {
    let name=input.into_iter().skip_while(|t| t.to_string()!="struct").nth(1).unwrap();
    format!("const _: () = {{ assert!(::core::mem::size_of::<{name}>() == 4, \"expected four bytes\"); }}; impl marker::Stamp for {name} {{}}").parse().unwrap()
}
#[proc_macro_derive(Runtime)]
pub fn extra(_: TokenStream) -> TokenStream {
    "pub fn runtime(x: bool) { assert!(x, \"runtime\"); }".parse().unwrap()
}
#[proc_macro_attribute]
pub fn keep(_: TokenStream, input: TokenStream) -> TokenStream { input }
"#,
        ),
        (
            "marker",
            "[dependencies]\nrelabelled={package='tool',path='../tool'}",
            r#"
pub use relabelled::Stamp;
pub trait Stamp {}
"#,
        ),
        (
            "example",
            "[dependencies]\nmarker={path='../marker'}",
            r#"
#[derive(marker::Stamp, Debug, PartialEq, Eq)]
pub struct Trailing(pub u32);
pub mod nested {
    use marker::Stamp;
    #[repr(C)]
    #[derive(Clone, Copy, Stamp)]
    pub struct First(pub u32);
    #[repr(C)]
    #[derive(marker::Stamp)]
    pub struct Second(pub u32);
    fn has_stamp<T: Stamp>(_: &T) {}
    pub fn run() -> u32 {
        let a = First(17);
        let b = Second(25);
        has_stamp(&a);
        has_stamp(&b);
        a.0 + b.0
    }
}
"#,
        ),
    ] {
        let dir = root.join(name);
        fs::create_dir_all(dir.join("src"))?;
        let edition = if name == "tool" { "2018" } else { "2024" };
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nversion='0.1.0'\nedition='{edition}'\n{deps}\n"),
        )?;
        fs::write(dir.join("src/lib.rs"), source)?;
    }
    ensure!(
        Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success(),
        "lockfile"
    );
    let flags = ["--target-dir=target".into()];
    let roots = ["example".into()];
    let mut g = graph::load(root, &roots, false, &flags)?;
    assert!(g["marker"].blockers.contains(PENDING));
    script::collect(root, &mut g, &roots, false, &flags)?;
    assert!(g["marker"].blockers.is_empty(), "{:?}", g["marker"].blockers);
    let host = &g["marker"].procedures["relabelled"];
    host.verify()?;
    let resolver = Resolver::new(&g)?;
    let folder = if staged { crate::staging::workspace()?.0 } else { root.to_owned() };
    let mut labels = BTreeMap::new();
    let mut units = Vec::new();
    for name in ["marker", "example"] {
        let (label, changes) = emit::generate(&folder, name, &g[name], &labels, &resolver)?;
        let text = fs::read_to_string(folder.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
        if name == "marker" {
            assert!(!text.contains("relabelled") && text.contains("pub trait Stamp"));
            assert_eq!(changes.iter().filter(|c| c["rule"] == "host derive import").count(), 1);
        } else {
            assert!(text.contains("use marker::Stamp;"));
            assert_eq!(text.matches("size_of").count(), 3);
            assert_eq!(text.matches("expected four bytes").count(), 3);
            assert_eq!(changes.iter().filter(|c| c["rule"] == "materialized derive").count(), 3);
            assert_eq!(changes.iter().filter(|c| c["rule"] == "builtin derive order").count(), 2);
            assert_eq!(changes.iter().filter(|c| c["rule"] == "const assertion diagnostic").count(), 2);
        }
        labels.insert(name.into(), label.clone());
        units.push((name.to_owned(), &g[name], label));
    }
    if staged {
        let driver = root.join("driver.rs");
        fs::write(
            &driver,
            r#"fn main(){
            let observed = example::nested::run();
            assert_eq!(observed,42);
            assert_eq!(example::Trailing(42),example::Trailing(observed));
            assert_eq!(format!("{:?}",example::Trailing(17)), "Trailing(17)");
            println!("{}", observed);
        }"#,
        )?;
        let refs = units.iter().map(|(id, p, label)| (id.clone(), *p, label.as_str())).collect::<Vec<_>>();
        return crate::compare::run_units(&folder, &refs, &driver, Default::default(), root, &resolver);
    }
    // Attribute macros are not derive invocations. Keeping one in target
    // source must prevent publication even if it was the identity function.
    fs::write(g["marker"].src.join("lib.rs"), "#[relabelled::keep] pub struct Thing;")?;
    let failed = emit::generate(&folder, "marker", &g["marker"], &BTreeMap::new(), &resolver).unwrap_err();
    assert!(format!("{failed:#}").contains("without procedural macros"), "{failed:#}");
    for (code, reason) in [
        ("#[derive(relabelled::Runtime)] pub struct X;", "changes Rust expansion"),
        ("#[cfg_attr(test, derive(relabelled::Runtime))] pub struct X;", "change under cfg(test)"),
    ] {
        fs::write(g["marker"].src.join("lib.rs"), code)?;
        let err = emit::generate(&folder, "marker", &g["marker"], &BTreeMap::new(), &resolver).unwrap_err();
        assert!(format!("{err:#}").contains(reason), "{err:#}");
    }
    // A captured digest cannot authorize a replacement artifact.
    let copy = root.join("changed.so");
    fs::write(&copy, "different")?;
    let mut altered = host.clone();
    altered.artifact = copy;
    assert!(altered.verify().is_err());
    Ok(())
}
