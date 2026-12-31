use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ffi::{OsStr,OsString};

macro_rules! distribute {
    ($target:ident,$values:ident) => {
        for batch in $values {
            $target.extend(batch);
        }
    };
}
macro_rules! reserve_then_append {
    ($target:ident,$values:ident) => {
        $target.reserve(32);
        distribute!($target,$values);
    };
}
pub fn insert<T:Copy+Ord>(set:&mut BTreeSet<T>, batches:Vec<Vec<&T>>) {
    distribute!(set,batches);
}
pub fn untouched(data:&mut Vec<u32>,batches:Vec<Vec<u32>>) {
    distribute!(data,batches);
}
pub fn borrowed(out:&mut OsString, items:Vec<Vec<&OsStr>>) {
    reserve_then_append!(out,items);
}
pub fn owned(out:&mut OsString, items:Vec<OsString>) {
    out.extend(items);
}
pub fn either(out:&mut OsString, items:Vec<Cow<'_,OsStr>>) {
    out.extend(items);
}
pub fn text(parts:Vec<Box<str>>)->String {
    let mut output=String::new();
    output.extend(parts);
    output
}
"#;

const CLIENT: &str = r#"
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ffi::{OsStr,OsString};
fn main(){
    let mut items=BTreeSet::new();
    batches::insert(&mut items,vec![vec![&7u32,&4],vec![],vec![&7,&9]]);
    assert_eq!(items.len(),3);
    assert!(items.contains(&4u32));
    let mut out=OsString::from("ok");
    batches::borrowed(&mut out,vec![vec![],vec![OsStr::new("β")],vec![OsStr::new("c")]]);
    batches::owned(&mut out,vec![OsString::from("1"),OsString::from("2")]);
    batches::either(&mut out,vec![Cow::Borrowed(OsStr::new("a")),Cow::Owned(OsString::from("b"))]);
    assert_eq!(out.as_encoded_bytes(),"okβc12ab".as_bytes());
    let text=batches::text(vec![String::from("a").into_boxed_str(),String::from("λ").into_boxed_str()]);
    assert_eq!(text,"aλ");
    let mut values=vec![4u32];
    batches::untouched(&mut values,vec![vec![7],vec![],vec![9,11]]);
    println!("{} {} {} {}",items.len(),out.len(),text,values[3]);
}
"#;

fn make(d: &Path, source: &str) -> Result<Graph> {
    let src = d.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Graph::from([("batches".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn exercise(root: &Path, runtime: bool) -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["batches"];
    let (label, changes) = emit::generate(root, "batches", p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|e| e["rule"] == "standard collection extension").context("missing extension")?;
    assert_eq!(report["sites"].as_array().unwrap().len(), 5);
    assert_eq!(report["expanded_blocks"].as_array().unwrap().len(), 2);
    assert_eq!(report["rust_mir_sha256"].as_array().unwrap().len(), 2);
    let dir = root.join(label.trim_start_matches("//")).join("src");
    let staged = fs::read_to_string(dir.join("lib.rs"))?;
    assert!(staged.contains("distribute!(data,batches)"));
    assert_eq!(staged.matches("use crate::__rt_bulk::Append as _;").count(), 5);
    assert_eq!(staged.matches(".__rt_extend(").count(), 5);
    assert_eq!(staged.matches("out.reserve(32)").count(), 1);
    let code = staged.split_once("\nmod __rt_bulk {\n").unwrap().1.strip_suffix("}\n").unwrap();
    assert_eq!(report["helper_sha256"], crate::reports::digest_bytes(code.as_bytes()));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    if runtime {
        let driver = d.path().join("main.rs");
        fs::write(&driver, CLIENT)?;
        crate::compare::run_units(root, &[("batches".into(), p, &label)], &driver, Default::default(), d.path(), &r)?;
    }
    Ok(())
}

#[test]
fn keeps_other_expansions_and_the_reservation() -> Result<()> {
    exercise(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires installed Rattle and Bazel"]
fn strict_collections() -> Result<()> {
    exercise(&crate::staging::workspace()?.0, true)
}

#[test]
fn clone_remains_observable_for_copy_elements() -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = make(d.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["batches"];
    let (label, _) = emit::generate(d.path(), "batches", p, &BTreeMap::new(), &r)?;
    let generated = d.path().join(label.trim_start_matches("//")).join("src");
    let test = r#"
use std::sync::atomic::{AtomicUsize,Ordering};
static CLONES:AtomicUsize=AtomicUsize::new(0);
#[derive(Debug,Copy,Eq,PartialEq,Ord,PartialOrd)]
struct Item(u32);
impl Clone for Item{
    fn clone(&self)->Self{CLONES.fetch_add(1,Ordering::Relaxed);*self}
}
fn main(){
    let mut set=BTreeSet::new();
    insert(&mut set,vec![vec![&Item(1),&Item(1)],vec![&Item(2)]]);
    println!("{} {}",set.len(),CLONES.load(Ordering::Relaxed));
}
"#;
    for (tag, src) in [("control", &p.src), ("dialect", &generated)] {
        let copy = d.path().join(tag);
        emit::copy(src, &copy)?;
        let src = copy;
        let file = src.join("observe.rs");
        let program = src.join("observe");
        fs::write(&file, format!("{}\n{test}", fs::read_to_string(src.join("lib.rs"))?))?;
        let build = std::process::Command::new("rustc")
            .args(["--edition=2024", "-O"])
            .arg(&file)
            .arg("-o")
            .arg(&program)
            .output()?;
        ensure!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
        let run = std::process::Command::new(program).output()?;
        ensure!(
            run.status.success() && run.stdout == b"2 3\n" && run.stderr.is_empty(),
            "unexpected {tag} clone count {run:?}"
        );
    }
    Ok(())
}

#[test]
fn excludes_other_traits_and_keeps_only_used_methods() -> Result<()> {
    let d = tempfile::tempdir()?;
    let code = r#"
pub struct Marker;
impl Marker{pub fn extend(&mut self,_:Vec<String>){}}
pub fn local(m:&mut Marker,i:Vec<String>){m.extend(i);}
pub fn add(x:&mut std::ffi::OsString,i:Vec<std::ffi::OsString>){x.extend(i);}
"#;
    let g = make(d.path(), code)?;
    let r = Resolver::new(&g)?;
    let (label, _) = emit::generate(d.path(), "batches", &g["batches"], &BTreeMap::new(), &r)?;
    let dir = d.path().join(label.trim_start_matches("//")).join("src");
    let helper = fs::read_to_string(dir.join("lib.rs"))?;
    assert!(!helper.contains("BTreeSet") && !helper.contains("Box<str>"));
    assert!(fs::read_to_string(dir.join("lib.rs"))?.contains("{m.extend(i);}"));
    Ok(())
}

#[test]
fn overlapping_and_conditional_inputs_are_refused() -> Result<()> {
    for (source, why) in [
        (format!("{SOURCE}\npub mod __rt_bulk {{}}\n"), "name collision"),
        (SOURCE.replace("pub fn insert", "#[cfg(not(test))] pub fn insert"), "change under cfg(test)"),
        (
            SOURCE.replace("distribute!(set,batches);", "let _=set.len();distribute!(set,batches);"),
            "standalone collection macro",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let g = make(d.path(), &source)?;
        let r = Resolver::new(&g)?;
        let err = emit::generate(d.path(), "batches", &g["batches"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "{why}: {err:#}");
    }
    Ok(())
}
