use super::*;
use crate::{compare, emit, graph::Graph};

const INPUT: &str = include_str!("../../fixtures/reach/shared_array.rs");
const CLIENT: &str = r#"
fn main() {
    let value = shared_test::Index::default();
    assert_eq!(value.buckets.len(), 1);
    assert_eq!(value.buckets[0].len(), 0);
    assert_eq!(shared_test::empty().len(), 0);
    assert_eq!(shared_test::fixed()[1], 1);
    let mut sum = 0u32;
    for n in 0..=255u8 {
        let pair = shared_test::split(n, 255 - n);
        let a = shared_test::shared([n, 255 - n]);
        let b = shared_test::local(255 - n, n);
        assert_eq!(a[0], pair.0[0]);
        assert_eq!(a[1], pair.1[0]);
        assert_eq!(a[0], b[1]);
        assert_eq!(a[1], b[0]);
        sum += u32::from(a[0]) + u32::from(b[0]);
    }
    println!("shared {sum}");
}
"#;

const OWNERS: &str = r#"
use std::cell::RefCell;
use std::sync::Arc;
struct Trace<'a>(&'a RefCell<Vec<u8>>, u8);
impl Drop for Trace<'_> {
    fn drop(&mut self) { self.0.borrow_mut().push(self.1); }
}
fn main() {
    let seen = RefCell::new(Vec::new());
    let first = shared_test::shared([Trace(&seen, 0), Trace(&seen, 1)]);
    let local = shared_test::local(Trace(&seen, 2), Trace(&seen, 3));
    let last = first.clone();
    let borrowed = Arc::downgrade(&last);
    assert!(Arc::ptr_eq(&first, &last));
    assert_eq!(Arc::strong_count(&last), 2);
    drop(first);
    assert!(seen.borrow().is_empty());
    drop(local);
    assert_eq!(*seen.borrow(), [2,3]);
    drop(last);
    assert!(borrowed.upgrade().is_none());
    assert_eq!(*seen.borrow(), [2,3,0,1]);
    assert_eq!(shared_test::shared([(); 3]).len(), 3);
}
"#;

fn graph(root: &Path, input: &str) -> Result<Graph> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), input)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    Ok(Graph::from([("shared_test".to_string(), p)]))
}

#[test]
fn inferred_elements_keep_ownership_and_destruction_order() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = graph(root, INPUT)?;
    let p = &g["shared_test"];
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "shared_test", p, &BTreeMap::new(), &r)?;
    let edit = changes.iter().find(|v| v["rule"] == RULE).context("missing array coercion")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 6);
    let src = root.join(label.trim_start_matches("//")).join("src");
    let result = fs::read_to_string(src.join("lib.rs"))?;
    assert!(result.contains("Arc::new([0, 1])"));
    assert!(result.contains("<Local<[_]> as ::std::convert::From<_>>::from([a, b])"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    for (client, expected) in [(CLIENT, b"shared 65280\n".as_slice()), (OWNERS, b"")] {
        for dir in [&p.src, &src] {
            compare::fixture::rust_client(root, &dir.join("lib.rs"), "shared_test", client, expected)?;
        }
    }
    Ok(())
}

#[test]
fn leaves_distinct_constructors_existing_handles_and_macros_alone() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(
        tmp.path(),
        r#"
        use std::sync::Arc as Handle;
        struct Arc;
        impl Arc { fn new(t:[u8;2]) -> Handle<[u8;2]> { Handle::new(t) } }
        fn other() -> Handle<[u8]> { Arc::new([1,2]) }
        fn previous(t:Handle<[u8;2]>) -> Handle<[u8]> { t }
        fn sized() -> Handle<[u8;2]> { Handle::new([1,2]) }
        fn boxed() -> Box<[u8]> { Box::new([1,2]) }
        fn converted() -> Handle<[u8]> { Handle::from([1,2]) }
        macro_rules! shared { () => { Handle::new([1,2]) } }
        fn expanded() -> Handle<[u8]> { shared!() }
    "#,
    )?;
    let p = &g["shared_test"];
    let r = Resolver::new(&g)?;
    let rows = r.discover("shared_test", p, &p.src)?;
    assert!(!candidate(&rows));
    assert_eq!(sites(&p.src, &rows, "from")?.len(), 1);
    Ok(())
}

#[test]
fn checks_both_configurations_and_rejects_stale_output() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), &format!("{INPUT}\n#[cfg(test)] fn extra()->Arc<[u8]>{{Arc::new([2])}}"))?;
    let p = &g["shared_test"];
    let r = Resolver::new(&g)?;
    let rows = || r.discover("shared_test", p, &p.src);
    let before = rows()?;
    let error = apply(&p.src, "shared_test", p, &r, &before).unwrap_err();
    assert!(error.to_string().contains("vary under cfg"), "{error:#}");
    let (expected, _) = rewrite(&p.src, sites(&p.src, &before, "new")?)?;
    let verified = rows()?;
    check(&p.src, &expected, &verified)?;
    assert!(check(&p.src, &expected, &verified.replace("\tArc\t", "\tRc\t")).is_err());
    assert!(check(&p.src, &expected, &verified.replace("[u8;", "[i8;")).is_err());
    assert!(check(&p.src, &expected, &before).is_err());
    assert!(replacement("Arc::<[u8; 1]>::new").is_err());
    assert!(replacement("Arc::from").is_err());
    Ok(())
}

#[test]
#[ignore = "strict stock library and client verdicts"]
fn strict_shared_arrays() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph(tmp.path(), INPUT)?;
    let p = &g["shared_test"];
    let r = Resolver::new(&g)?;
    let (label, _) = emit::generate(&root, "shared_test", p, &BTreeMap::new(), &r)?;
    let driver = tmp.path().join("main.rs");
    fs::write(&driver, CLIENT)?;
    eprintln!("shared array library {label}");
    compare::run_units(&root, &[("shared_test".into(), p, &label)], &driver, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing array driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict shared array verdict"
    );
    eprintln!("shared array verdict {client}");
    Ok(())
}
