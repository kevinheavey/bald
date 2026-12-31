use super::*;

const PROGRAM: &str = r#"
use core::cell::Cell;
use counts::Meter;
fn main() {
    let n = Cell::new(0);
    let ordinary = Meter(&n, false).count();
    assert_eq!(ordinary, 1);
    assert_eq!(Meter(&n, true).count(), 0);
    assert_ne!(Meter(&n, false).count(), 0);
    assert_eq!(n.get(), 3);
    let plain = [1u8, 2, 3].iter().count();
    assert_eq!(plain, 3);
    println!("{ordinary} {} {plain}", n.get());
}
"#;

#[test]
fn repeated_counts_share_the_original_fold_instance() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = fixture(root, SOURCE)?;
    let (label, _) = emit::generate(root, "counts", &p, &BTreeMap::new(), &r)?;
    let library = root.join(label.trim_start_matches("//")).join("src");
    let src = root.join("client");
    fs::create_dir(&src)?;
    let main = src.join("main.rs");
    fs::write(&main, PROGRAM)?;
    let expected = b"1 3 3\n";
    let lib = run_rust(root, &p.src, &src, expected)?;
    let result = client(root, &label, "counts", &lib, &src, &r)?.unwrap();
    assert_eq!(result["files"][0]["counts"].as_object().unwrap().len(), 3);
    assert_eq!(result["concrete"].as_object().unwrap().values().next().unwrap(), 1);
    let rewritten = fs::read_to_string(&main)?;
    assert!(rewritten.contains("[1u8, 2, 3].iter().count()"));
    run_rust(root, &library, &src, expected)?;
    Ok(())
}

#[test]
fn count_in_a_user_macro_is_not_an_assertion() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let text = format!(
        r#"{SOURCE}
macro_rules! assert_eq {{
    ($x:expr,$y:expr) => {{ ($x, stringify!($x)) }}
}}
pub fn run(m: Meter<'_>) -> (usize, &'static str) {{ assert_eq!(m.count(), 0) }}
"#
    );
    let p = fixture(root, &text)?;
    let error = emit::generate(root, "counts", &p, &BTreeMap::new(), &r).unwrap_err();
    ensure!(format!("{error:#}").contains("opaque macro"), "{error:#}");
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn repeated_counts_execute_under_rattle() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let p = fixture(tmp.path(), SOURCE)?;
    let (label, _) = emit::generate(&root, "counts", &p, &BTreeMap::new(), &r)?;
    let driver = tmp.path().join("client.rs");
    fs::write(&driver, PROGRAM)?;
    crate::compare::run_units(&root, &[("counts".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)
}
