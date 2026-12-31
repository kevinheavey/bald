use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
use std::borrow::Cow as Storage;
pub trait Gather<T> {
    fn gather<I>(values:I) -> Self where I:IntoIterator<Item=T>;
}
impl<T> Gather<T> for Vec<T> {
    fn gather<I>(values:I)->Self where I:IntoIterator<Item=T> {values.into_iter().collect()}
}
impl Gather<char> for String {
    fn gather<I>(values:I)->Self where I:IntoIterator<Item=char> {values.into_iter().collect()}
}
impl<'p, B, A> Gather<A> for Storage<'p, B>
where
    B: ToOwned<Owned: Gather<A>> + ?Sized,
    A: Send,
{
    fn gather<I>(values:I)->Self where I:IntoIterator<Item=A> {
        Storage::Owned(B::Owned::gather(values))
    }
}
"#;
fn make(d: &Path, s: &str) -> Result<Graph> {
    let src = d.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), s)?;
    Ok(Graph::from([("gathering".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn exercise(root: &Path, strict: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["gathering"];
    let (label, changes) = emit::generate(root, "gathering", p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|c| c["rule"] == "generic owned collection").context("missing Cow delegation")?;
    let path = root.join(label.trim_start_matches("//"));
    let reference = path.join("rust-reference/src");
    assert_eq!(report["sites"][0]["trait"], "::Gather");
    assert_eq!(report["sites"][0]["reference"], "B");
    assert_eq!(report["rust_reference_sha256"], emit::hash(&reference)?);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    assert_eq!(fs::read_to_string(reference.join("lib.rs"))?, SOURCE);
    let dialect = fs::read_to_string(path.join("src/lib.rs"))?;
    assert_eq!(
        dialect,
        SOURCE
            .replace("'p, B, A", " B, A")
            .replace("Storage<'p, B>", "Storage<B, B::Owned>")
            .replace("ToOwned<Owned: Gather<A>> + ?Sized", "::std::borrow::IntoOwned<Owned: Gather<A>>")
    );
    if strict {
        let driver = d.path().join("main.rs");
        fs::write(
            &driver,
            r#"
use std::borrow::Cow;
use gathering::Gather;
fn main(){
    let text:Cow<'_,str>=Cow::gather(['r','λ','é']);
    let slice:Cow<'_,[u32]>=Cow::gather([13u32,5,8]);
    let sized:Cow<'_,Vec<u32>>=Cow::gather([3u32,7]);
    match text {Cow::Owned(s)=>println!("{}",s), Cow::Borrowed(_)=>panic!("expected owned text")}
    match slice {Cow::Owned(v)=>println!("{} {}",v.len(),v[2]), Cow::Borrowed(_)=>panic!("expected owned slice")}
    match sized {Cow::Owned(v)=>println!("{} {}",v.len(),v[1]), Cow::Borrowed(_)=>panic!("expected owned data")}
}"#,
        )?;
        crate::compare::run_units(root, &[("gathering".into(), p, &label)], &driver, Default::default(), d.path(), &r)?;
    }
    Ok(())
}
#[test]
fn delegates_to_the_owner_and_preserves_the_reference() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}
#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_owned_collection() -> Result<()> {
    exercise(&crate::staging::workspace()?.0, true)
}
#[test]
fn type_aliases_and_different_factories_are_not_delegations() -> Result<()> {
    for source in [
        SOURCE.replace("use std::borrow::Cow as Storage;", "type Storage<'q, X> = std::borrow::Cow<'q, X>;"),
        SOURCE.replace(
            "Storage::Owned(B::Owned::gather(values))",
            "let result=B::Owned::gather(values);Storage::Owned(result)",
        ),
        SOURCE.replace("Storage::Owned(B::Owned::gather(values))", "panic!(\"side condition\")"),
    ] {
        let d = tempfile::tempdir()?;
        let g = make(d.path(), &source)?;
        let p = &g["gathering"];
        let r = Resolver::new(&g)?;
        assert!(!candidate(&r.discover_mode("gathering", p, &p.src, false)?));
    }
    Ok(())
}
#[test]
fn explicit_qualification_and_changed_obligations_are_refused() -> Result<()> {
    for (source, why) in [
        (SOURCE.replace("B::Owned::gather", "<B as ToOwned>::Owned::gather"), "expected a projection"),
        (SOURCE.replace(" + ?Sized,", " + ?Sized + 'p,"), "expected ToOwned"),
        (SOURCE.replace("impl<'p,", "#[cfg(not(test))] impl<'p,"), "changes under cfg(test)"),
    ] {
        let d = tempfile::tempdir()?;
        let g = make(d.path(), &source)?;
        let r = Resolver::new(&g)?;
        let e = emit::generate(d.path(), "gathering", &g["gathering"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{e:#}").contains(why), "expected {why} in {e:#}");
    }
    Ok(())
}
