use super::super::*;
use super::views;
use crate::resolve::Resolver;

fn locked_consumer(root: &Path, source: &str) -> Result<PathBuf> {
    let repo = root.join("consumer");
    fs::create_dir_all(repo.join("src"))?;
    fs::write(repo.join("src/main.rs"), source)?;
    fs::write(
        repo.join("Cargo.toml"),
        r#"[package]
name="consumer"
version="0.0.0"
edition="2024"
[workspace]
[dependencies]
serde_core={version="1",default-features=false,features=["std"]}
"#,
    )?;
    // Resolve from the application's lock, including versions Cargo
    // would exclude from a fresh resolution.
    fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../Cargo.lock"), repo.join("Cargo.lock"))?;
    let lock =
        Command::new("cargo").current_dir(&repo).args(["metadata", "--offline", "--format-version=1"]).output()?;
    ensure!(lock.status.success(), "{}", String::from_utf8_lossy(&lock.stderr));
    Ok(repo)
}

#[test]
#[ignore = "requires the locked dependency, rustc-dev and Cargo"]
fn checked_serde_views() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let repo = locked_consumer(root, "fn require<T:serde_core::Serialize>(){} fn main(){require::<Vec<u8>>();}")?;
    let flags = ["--release".to_string()];
    let mut graph = crate::graph::load(&repo, &["consumer".into()], false, &flags)?;
    let unit = "serde_core";
    let wrapper = root.join("compiler");
    build_wrapper(&wrapper)?;
    let capture = |name: &str, cuts: &[Cut]| -> Result<PathBuf> {
        let dir = root.join(name);
        overlay(&dir, cuts)?;
        trace_for(&repo, &wrapper, &dir, "consumer", &flags, &[unit.into()])?;
        Ok(dir)
    };
    let old = capture("before", &[])?;
    crate::script::import(&mut graph, fs::File::open(old.join("cargo.jsonl"))?)?;
    let p = &graph[unit];
    let traces = read(&old, &[unit.into()])?;
    let r = Resolver::new(&graph)?;
    let cuts = views::plan(&old, unit, p, &traces[unit], &r, &[])?;
    ensure!(cuts.iter().filter(|c| c.reason == views::IMPL).count() == 9, "unexpected view inventory");
    ensure!(cuts.iter().filter(|c| c.reason == views::IMPORT).count() == 2, "unexpected import inventory");
    let (projected, _) = local_check(&graph, &r, unit, &cuts, &root.join("local"))?;
    let after = capture("after", &cuts)?;
    let matched = compare(&old, &after, &cuts)?;
    eprintln!("selected application {matched}");
    ensure!(matched["renumbered_bodies"].as_u64().unwrap() > 0 && matched["renumbered_targets"].as_u64().unwrap() > 0);
    let fmt = super::dyn_format::apply(&after, &p.src, unit, &projected, &r)?.context("missing formatter")?;
    let trial = root.join("formatter");
    overlay(&trial, &cuts)?;
    let overlay = trial.join("overlay").join(fmt.patch.path.strip_prefix("/")?);
    fs::create_dir_all(overlay.parent().unwrap())?;
    fs::copy(projected.src.join(&fmt.patch.file), overlay)?;
    fs::write(trial.join("bindings-only"), "")?;
    trace_for(&repo, &wrapper, &trial, "consumer", &flags, &[unit.into()])?;
    let key = unit.to_owned();
    let changes = BTreeMap::from([(key.clone(), (&key, Layout::Display(Box::new(fmt))))]);
    layout::validate(&after, &trial, &traces, &changes)?;
    // A retained inner impl must refer to the reindexed enclosing method.
    // Replay a stale parent hash while keeping the inner signature intact.
    let rows = super::read(&old, unit)?;
    let now = super::read(&after, unit)?;
    let (row, parent) = now
        .iter()
        .filter(|r| r.kind == "impl")
        .find_map(|r| {
            let previous =
                rows.iter().find(|p| p.invocation == r.invocation && p.lo == r.lo && p.identity == r.identity)?;
            (previous.scope != r.scope).then_some((r, previous.scope.clone()))
        })
        .context("no nested implementation to verify")?;
    let file = after.join(format!("{unit}.markers"));
    let text = fs::read_to_string(&file)?;
    let line = text.lines().find(|s| s.split('\t').nth(6) == Some(&row.id)).unwrap();
    fs::write(&file, text.replacen(line, &line.replacen(&row.scope, &parent, 1), 1))?;
    let err = compare(&old, &after, &cuts).unwrap_err();
    ensure!(format!("{err:#}").contains("enclosing method"), "{err:#}");
    Ok(())
}
#[test]
fn only_unused_resolved_implementations_in_an_external_dependency() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let src = root.join("views/src");
    fs::create_dir_all(&src)?;
    fs::write(root.join("views/Cargo.toml"), "[package]\nname='views'\nversion='0.1.0'\nedition='2024'\n")?;
    fs::write(
        src.join("lib.rs"),
        r#"
#![deny(unused_imports)]
mod imports;
use imports::*;
pub trait Measure {fn measure<T>(&self,_:T)->usize;}
pub trait Check {fn check<T>(&self,_:T)->bool;}
impl Measure for OsStr {fn measure<T>(&self,_:T)->usize{self.len()}}
impl Measure for OsString {fn measure<T>(&self,x:T)->usize{self.as_os_str().measure(x)}}
impl Check for OsStr {fn check<T>(&self,_:T)->bool{true}}
impl Measure for CStr {fn measure<T>(&self,_:T)->usize{self.to_bytes().len()}}
macro_rules! one{($t:ty)=>{impl Check for $t{ fn check<T>(&self,_:T)->bool{false}}};}
one!(Box<std::ffi::CStr>);
macro_rules! two{($t:ty)=>{
    impl Check for $t{fn check<T>(&self,_:T)->bool{true}}
    pub fn always_needed()->usize{42}
};}
two!(std::path::Path);
impl<'a,T:?Sized+ToOwned> Measure for std::borrow::Cow<'a,T> {
    fn measure<U>(&self,_:U)->usize{1}
}
pub struct Path;
impl Check for Path {fn check<T>(&self,_:T)->bool{false}}
pub struct Tail;
impl Measure for Tail {fn measure<T>(&self,_:T)->usize{self.other()}}
impl Tail {fn other(&self)->usize{99}}
pub fn owned()->OsString{OsString::new()}
"#,
    )?;
    fs::write(
        src.join("imports.rs"),
        r#"
macro_rules! emit{()=> {
    #[cfg(unix)]
    pub use std::ffi::CStr;
    #[cfg(unix)]
    pub use std::ffi::{OsString,OsStr};
};}
emit!();
"#,
    )?;
    let app = super::tests::consumer(
        root,
        "views={path='../views'}",
        r#"
use views::{Measure,Check};
fn main(){
    assert_eq!(views::Tail.measure(()),99);
    assert!(std::ffi::OsStr::new("a").check(()));
    assert_eq!(views::always_needed(),42);
    assert!(views::owned().is_empty());
}"#,
    )?;
    let wrapper = root.join("compiler");
    build_wrapper(&wrapper)?;
    let flags = ["--release".into()];
    let graph = graph::load(&app, &["consumer".into()], false, &flags)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["views"];
    ensure!(p.external);
    let capture = |name: &str, cuts: &[Cut]| -> Result<PathBuf> {
        let dir = root.join(name);
        overlay(&dir, cuts)?;
        trace_for(&app, &wrapper, &dir, "consumer", &flags, &["views".into()])?;
        Ok(dir)
    };
    let first = capture("before", &[])?;
    let data = read(&first, &["views".into()])?;
    let ev = &data["views"];
    let plan = |ev: &Evidence| views::plan(&first, "views", p, ev, &r, &[]);
    let cuts = plan(ev)?;
    let inventory = |cuts: &[Cut]| -> Result<Vec<String>> {
        cuts.iter().map(|c| Ok(fs::read_to_string(&c.path)?[c.range.clone()].to_owned())).collect()
    };
    let sites = inventory(&cuts)?;
    ensure!(sites.len() == 6, "{sites:?}");
    for expected in [
        "Measure for OsStr {",
        "Measure for OsString",
        "Measure for CStr",
        "one!(",
        "Measure for std::borrow::Cow",
        "pub use std::ffi::CStr;",
    ] {
        ensure!(sites.iter().any(|s| s.contains(expected)), "{expected} missing in {sites:?}");
    }
    let mut local = p.clone();
    local.external = false;
    ensure!(views::plan(&first, "views", &local, ev, &r, &[])?.is_empty());
    let projected = local_check(&graph, &r, "views", &cuts, &root.join("clean"))?.0;
    let source = fs::read_to_string(projected.src.join("lib.rs"))?;
    for keep in ["impl Check for OsStr", "impl Check for Path", "two!(std::path::Path)", "impl Measure for Tail"] {
        ensure!(source.contains(keep), "missing {keep}");
    }
    let after = capture("after", &cuts)?;
    let matched = compare(&first, &after, &cuts)?;
    ensure!(matched["renumbered_bodies"].as_u64().unwrap() > 0);
    let file = after.join("views.markers");
    let text = fs::read_to_string(&file)?;
    let row = text.lines().find(|s| s.starts_with("view\t")).context("missing retained view")?;
    fs::write(&file, text.replace(row, &format!("{row}-other")))?;
    ensure!(compare(&first, &after, &cuts).is_err());
    fs::write(&file, text)?;
    fs::write(
        app.join("src/main.rs"),
        r#"
use views::Measure;
fn main(){assert_eq!(views::owned().measure(()),0);}
"#,
    )?;
    let live = capture("live", &[])?;
    let used = read(&live, &["views".into()])?;
    let kept = views::plan(&live, "views", p, &used["views"], &r, &[])?;
    let retained = inventory(&kept)?;
    ensure!(
        !retained.iter().any(|s| s.contains("Measure for OsStr"))
            && retained.iter().any(|s| s.contains("impl Check for OsStr"))
            && retained.iter().any(|s| s.contains("Measure for CStr")),
        "{retained:?}"
    );
    let again = capture("retained", &kept)?;
    compare(&live, &again, &kept)?;
    // A bound alone can require an implementation without any method
    // call. The same omission must then fail the client recheck.
    fs::write(app.join("src/main.rs"), "fn needs<T:?Sized+views::Measure>(){} fn main(){needs::<std::ffi::OsStr>();}")?;
    capture("bound", &[])?;
    let error = capture("missing", &cuts).unwrap_err();
    ensure!(format!("{error:#}").contains("Measure"), "unexpected failure {error:#}");
    Ok(())
}

#[test]
#[ignore = "requires pinned dependency sources and the staged Rattle toolchain"]
fn borrowed_paths_and_errors_in_serde_application() -> Result<()> {
    const MAIN: &str = include_str!("../../../fixtures/reach/borrowed_paths.rs");
    const EXPECTED:&[u8]=b"invalid value: byte array, expected a borrowed path\ninvalid type: integer `19`, expected a path\ninvalid length 3, expected four bytes\n";
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let repo = locked_consumer(root, MAIN)?;
    let flags = ["--release".to_string()];
    let wrapper = root.join("compiler");
    build_wrapper(&wrapper)?;
    let unit = "serde_core";
    let targets = [unit.to_owned()];
    let capture = |dir: &Path| trace_for(&repo, &wrapper, dir, "consumer", &flags, &targets);
    let original = root.join("original");
    let reduced = root.join("reduced");
    let reports = root.join("reports");
    capture(&original)?;
    let mut graph = graph::load(&repo, &["consumer".into()], false, &flags)?;
    crate::script::import(&mut graph, fs::File::open(original.join("cargo.jsonl"))?)?;
    let r = Resolver::new(&graph)?;
    crate::compare::fixture::rust_graph_client(&graph, &r, unit, MAIN, EXPECTED)?;
    drop(r);
    let checked = evaluate(&repo, "consumer", &targets, &flags, (&original, &reduced), &reports, capture);
    let report: Value = serde_json::from_slice(&fs::read(reports.join("report.json"))?)?;
    let lib = &report["libraries"][unit];
    ensure!(
        report["validated"] == true && lib["layout_validated"] == true && lib["decision"] == "application subset",
        "view projection failed: {} {} {} {}",
        lib["decision"],
        lib["diagnostic"],
        lib["retained_views"],
        lib["layout_refusal"]
    );
    let probes: Value = serde_json::from_slice(&fs::read(reports.join("probes.json"))?)?;
    ensure!(probes[unit]["stage"] == "passed MIR", "compiler refused the translated library: {}", probes[unit]);
    checked?;
    let paths = lib["transformations"]
        .as_array()
        .context("missing translation details")?
        .iter()
        .find(|change| change["rule"] == "borrow a path from str")
        .context("missing path views")?;
    ensure!(paths["sites"].as_array().unwrap().len() == 2, "unexpected path conversion inventory");
    let label = report["labels"][unit].as_str().context("missing translated dependency")?;
    eprintln!("application {} {label}", report["comparison"]);
    let (workspace, _) = crate::staging::workspace()?;
    crate::compare::fixture::linked_client(&workspace, label, MAIN, EXPECTED, "cc_deps=[],", |_| Ok(()))
}
