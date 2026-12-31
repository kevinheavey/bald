use super::*;
use crate::{emit, graph::Graph};

fn add(g: &mut Graph, root: &Path, name: &str, source: &str, deps: &[&str]) -> Result<()> {
    let src = root.join(name).join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    g.insert(
        name.into(),
        Package {
            src,
            edition: "2024".into(),
            deps: deps.iter().map(|s| s.to_string()).collect(),
            ..Default::default()
        },
    );
    Ok(())
}

const PROVIDER: &str = r#"
pub struct Slot;
impl Slot {
    pub fn record<E: 'static>(_:E) -> core::any::TypeId {core::any::TypeId::of::<E>()}
    pub fn outer<C:'static>(self,_:C)->core::any::TypeId{core::any::TypeId::of::<C>()}
}
pub struct Another;
impl Another {
    pub fn record<E:'static>(_:E)->bool{true}
}
pub trait Check {
    fn identify<T:'static>(_:T)->core::any::TypeId{core::any::TypeId::of::<T>()}
}
"#;
const CONSUMER: &str = r#"
pub fn forward(value:impl std::error::Error+Send+Sync+'static) -> core::any::TypeId{choose(value)}
pub fn choose(value:impl std::error::Error+Send+Sync+'static) -> core::any::TypeId{parent::Slot::record(value)}
pub fn named<C:'static>(value:C)->core::any::TypeId{parent::Slot.outer(value)}
pub struct Local;
impl parent::Check for Local {
    fn identify<U:'static>(_:U)->core::any::TypeId{core::any::TypeId::of::<bool>()}
}
pub fn plain<E:'static>(v:E)->bool{parent::Another::record(v)}
pub fn has<T:std::error::Error+'static>(e:&(dyn std::error::Error+'static))->bool{get::<T>(e)}
fn get<T:std::error::Error+'static>(e:&(dyn std::error::Error+'static))->bool{e.is::<T>()}
"#;

#[test]
fn follow_only_the_resolved_dependency_parameter() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut g = Graph::new();
    add(&mut g, root, "parent", PROVIDER, &[])?;
    add(&mut g, root, "child", CONSUMER, &["parent"])?;
    add(
        &mut g,
        root,
        "next",
        r#"
pub fn check<F:'static+std::error::Error>(err:&(dyn std::error::Error+'static))->bool{
    child::has::<F>(err)
}
pub fn keep<C:'static>(v:C)->core::any::TypeId{child::named(v)}
"#,
        &["child"],
    )?;
    let r = Resolver::new(&g)?;
    let mut labels = BTreeMap::new();
    for (name, any, outline) in [("parent", 3, 0), ("child", 4, 2), ("next", 1, 1)] {
        let (label, edits) = emit::generate(root, name, &g[name], &labels, &r)?;
        let count = |bound: &str| edits.iter().filter(|e| e["witness"] == bound).count();
        assert_eq!(count("Any"), any, "{name}");
        assert_eq!(count("NotGeneric"), outline, "{name}");
        let tree = crate::support::checked_package(root, &label, name)?;
        let staged = fs::read_to_string(tree.join("src/lib.rs"))?;
        assert_eq!(staged.contains(TARGET), outline > 0);
        assert!(!staged.contains(CONTROL));
        if name == "child" {
            assert!(staged.contains("plain<E:'static>"));
            assert!(staged.contains("identify<U:'static + ::core::any::Any>"));
            assert_eq!(staged.matches("Sync+'static + ::core::any::Any").count(), 2);
        }
        labels.insert(name.into(), label);
    }
    fs::write(g["parent"].src.join("lib.rs"), format!("{PROVIDER} // changed"))?;
    assert!(imports(root, &g["child"], &labels, &r).is_err());
    fs::write(g["parent"].src.join("lib.rs"), PROVIDER)?;
    assert!(!imports(root, &g["child"], &labels, &r)?.is_empty());
    let path = root.join(labels["parent"].trim_start_matches("//")).join(MANIFEST);
    fs::remove_file(path)?;
    assert!(imports(root, &g["child"], &labels, &r).is_err());
    Ok(())
}

#[test]
fn refuse_a_generic_error_query_and_a_colliding_witness_module() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let prelude = r#"
#[derive(Debug)]
struct Wrapper<T>(T);
impl<T:std::fmt::Debug> std::fmt::Display for Wrapper<T>{
 fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result{write!(f,"wrapper")}
}
impl<T:std::fmt::Debug> std::error::Error for Wrapper<T>{}
"#;
    for (example, why) in [
        ("fn check(e:&(dyn std::error::Error+'static))->bool{e.is::<Wrapper<u8>>()}", "non-generic"),
        (
            "fn check<T:std::error::Error+'static>(e:&(dyn std::error::Error+'static))->bool{e.is::<T>()} mod __bald_identity{}",
            "reserved identity",
        ),
    ] {
        let mut g = Graph::new();
        add(&mut g, tmp.path(), "demo", &format!("{prelude}{example}"), &[])?;
        let r = Resolver::new(&g)?;
        let pkg = &g["demo"];
        let error = apply(&pkg.src, "demo", pkg, &r, "").unwrap_err();
        assert!(format!("{error:#}").contains(why), "{error:#}");
    }
    Ok(())
}

#[test]
#[ignore = "requires the locked Bald and anyhow sources"]
fn real_diagnostic_obligations() -> Result<()> {
    let name = "bald-error";
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let flags = ["--release", "--lib"].map(String::from);
    let mut g = graph::load(repo, &[name.into()], false, &flags)?;
    let selected = graph::closure(&g, &[name.into()])?;
    g.retain(|k, _| selected.contains(k));
    crate::script::collect(repo, &mut g, &[name.into()], false, &flags)?;
    let r = Resolver::new(&g)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let (dep, _) = emit::generate(root, "anyhow", &g["anyhow"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("anyhow".to_string(), dep)]);
    let p = &g[name];
    let incoming = imports(root, p, &labels, &r)?;
    let src = root.join("src");
    emit::copy(&p.src, &src)?;
    let id = graph::ident(name);
    let edits = apply(&src, &id, p, &r, &incoming)?;
    finalize(&src, &id, p, &edits)?;
    let count = |bound: &str| edits.iter().filter(|e| e["witness"] == bound).count();
    assert_eq!(count("Any"), 8);
    assert_eq!(count("NotGeneric"), 2);
    let text = fs::read_to_string(src.join("lib.rs"))?;
    assert_eq!(text.matches("crate::__bald_identity::NotGeneric").count(), 2);
    assert_eq!(text.matches("::core::any::Any").count(), 8);
    assert!(text.contains(TARGET));
    Ok(())
}
