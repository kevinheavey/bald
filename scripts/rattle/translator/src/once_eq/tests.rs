use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const SOURCE: &str = r#"
use std::sync::OnceLock as Slot;
pub struct Pair<T>(pub Slot<T>,pub Slot<T>);
impl<T: PartialEq> Pair<T> {
    pub fn same(&self)->bool{ self.0 == self.1 }
}
fn right(left:&Slot<u64>)->Slot<u64>{
    assert!(left.set(17).is_ok());
    let rhs=Slot::new();
    assert!(rhs.set(17).is_ok());
    rhs
}
pub fn order()->bool{
    let left=Slot::new();
    left==right(&left)
}
"#;
const CLIENT: &str = r#"
use state::{Pair,order};
use std::sync::OnceLock;
fn main(){
    let a:Pair<u32>=Pair(OnceLock::new(),OnceLock::new());
    assert!(a.same());
    assert!(a.0.set(3).is_ok());
    assert!(!a.same());
    assert!(a.1.set(3).is_ok());
    assert!(a.same());
    let b=Pair(OnceLock::new(),OnceLock::new());
    assert!(b.0.set(1).is_ok());
    assert!(b.1.set(2).is_ok());
    assert!(!b.same());
    assert!(order());
    println!("once equality");
}
"#;

fn graph(d: &Path, s: &str) -> Result<Graph> {
    let src = d.join("source");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), s)?;
    Ok(Graph::from([(
        "state".into(),
        Package {
            src,
            edition: "2024".into(),
            profile: json!({"debug_assertions":false,"overflow_checks":false}),
            ..Default::default()
        },
    )]))
}

fn run(root: &Path, strict: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = graph(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["state"];
    let (label, edits) = emit::generate(root, "state", p, &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|e| e["rule"] == "OnceLock equality").context("missing OnceLock equality")?;
    assert_eq!(report["sites"].as_array().unwrap().len(), 2);
    assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
    let generated = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    ensure!(generated.contains("crate::__bald_once_eq(&(left), &(right(&left)))"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    let file = d.path().join("main.rs");
    if strict {
        fs::write(&file, CLIENT)?;
        crate::compare::run_units(root, &[("state".into(), p, &label)], &file, Default::default(), d.path(), &r)?;
    } else {
        let bin = d.path().join("main");
        for s in [SOURCE, &generated] {
            fs::write(&file, format!("{s}\n{}", CLIENT.replace("use state::{Pair,order};", "")))?;
            ensure!(
                Command::new("rustc")
                    .args(["--edition=2024", "-Dwarnings", "-O"])
                    .arg(&file)
                    .arg("-o")
                    .arg(&bin)
                    .status()?
                    .success(),
                "building lock comparison"
            );
            ensure!(Command::new(&bin).status()?.success(), "early lock read");
        }
        let corrupt = generated.replace("a.get() == b.get()", "b.get() == a.get()");
        ensure!(corrupt != generated);
        fs::write(p.src.join("lib.rs"), corrupt)?;
        ensure!(r.once_eq("state", p, &p.src, false)?.is_empty(), "reversed lock loads passed MIR comparison");
    }
    Ok(())
}

#[test]
fn check_optimized_impl_and_operand_order() -> Result<()> {
    run(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_lock_reads() -> Result<()> {
    run(&crate::staging::workspace()?.0, true)
}

#[test]
fn only_the_resolved_standard_type() -> Result<()> {
    let fake = "#[derive(PartialEq)] pub struct OnceLock<T>(T); pub fn same(x:OnceLock<u8>,y:OnceLock<u8>)->bool{x==y}";
    let d = tempfile::tempdir()?;
    let g = graph(d.path(), fake)?;
    let r = Resolver::new(&g)?;
    let p = &g["state"];
    let (label, edits) = emit::generate(d.path(), "state", p, &BTreeMap::new(), &r)?;
    assert!(!edits.iter().any(|e| e["rule"] == "OnceLock equality"));
    assert_eq!(fs::read_to_string(d.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?, fake);
    for (code, why) in [
        (SOURCE.replace("pub fn order", "#[cfg(not(test))]\npub fn order"), "changes under"),
        (SOURCE.to_owned() + "\nfn __bald_once_eq(){}\n", "name collision"),
    ] {
        fs::write(p.src.join("lib.rs"), code)?;
        let e = emit::generate(d.path(), "state", p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{e:#}").contains(why), "{e:#}");
    }
    Ok(())
}
