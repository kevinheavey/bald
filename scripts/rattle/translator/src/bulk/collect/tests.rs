use super::*;
use crate::{emit, graph::Graph};

const SOURCE: &str = r#"
#![deny(warnings)]
use std::ffi::{OsStr, OsString};
pub fn build(a:&OsStr,b:&OsStr,c:&OsStr)->OsString{OsString::from_iter([a,b,c])}
pub fn append(v:Vec<&OsStr>)->OsString{std::ffi::OsString::from_iter(v)}
"#;

fn graph(root: &Path, text: &str) -> Result<Graph> {
    let src = root.join("batch/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Graph::from([("batch".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn translation(root: &Path, runtime: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), SOURCE)?;
    let p = &g["batch"];
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "batch", p, &BTreeMap::new(), &r)?;
    let report =
        edits.iter().find(|e| e["rule"] == "collect borrowed OS strings").context("missing OS collection rewrite")?;
    assert_eq!(report["sites"].as_array().unwrap().len(), 2);
    assert_eq!(report["comparisons"].as_array().unwrap().len(), 2);
    assert_eq!(report["operation_fingerprints"].as_array().unwrap().len(), 2);
    assert_eq!(report["operation_fingerprints"][0], report["operation_fingerprints"][1]);
    let generated = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    let code = fs::read_to_string(generated)?;
    assert!(code.starts_with(&SOURCE.replace("from_iter", METHOD)));
    assert_eq!(code.matches(CODE).count(), 1);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, SOURCE);
    if runtime {
        let client = tmp.path().join("client.rs");
        fs::write(
            &client,
            r#"
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
fn main(){
    let prefix=OsStr::from_bytes(b"\xff");
    let blank=OsStr::new("");
    let suffix=OsStr::from_bytes(b"\x00x\xfe");
    let mut count=0;
    for piece in [prefix,blank,suffix,OsStr::new("ß"),OsStr::new("/..")] {
        let first=batch::build(prefix,piece,suffix);
        let second=batch::append(vec![prefix,piece,suffix]);
        let mut expected=prefix.as_bytes().to_vec();
        expected.extend_from_slice(piece.as_bytes());
        expected.extend_from_slice(suffix.as_bytes());
        assert_eq!(first.as_os_str().as_bytes(),expected.as_slice());
        assert_eq!(second.as_os_str().as_bytes(),expected.as_slice());
        count+=1;
    }
    assert!(batch::append(Vec::new()).is_empty());
    println!("{} arrays and {} vectors",count,count+1);
}
"#,
        )?;
        crate::compare::run_units(root, &[("batch".into(), p, &label)], &client, Default::default(), tmp.path(), &r)?;
    }
    Ok(())
}

#[test]
fn array_and_vector_match_std_mir() -> Result<()> {
    translation(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_borrowed_os_strings() -> Result<()> {
    translation(&crate::staging::workspace()?.0, true)
}

#[test]
fn rejects_changed_loop_and_unexpected_dispatch() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), SOURCE)?;
    let r = Resolver::new(&g)?;
    let p = &g["batch"];
    let (plan, _) = inspect(&p.src, &r.discover("batch", p, &p.src)?, false)?;
    assert_eq!(plan.values().map(BTreeSet::len).sum::<usize>(), 2);
    redirect(&p.src, &plan)?;
    let good = r.optimized_collection("batch", p, &p.src, false)?;
    assert_eq!(inspect(&p.src, &good, true)?.0, plan);
    let raw = r.executable_fingerprints("batch", p, &p.src, false, false, BodyRule::OsCalls)?;
    assert!(caller(&p.src, &raw, &plan, true).is_ok());
    assert!(caller(&p.src, &raw.replace("os_route\t", "ignored\t"), &plan, true).is_err());
    assert!(caller(&p.src, &raw.replace("os_helper\t", "ignored\t"), &plan, true).is_err());
    let file = p.src.join("lib.rs");
    let src = fs::read_to_string(&file)?;
    fs::write(file, src.replace("out.push(piece);", "out.push(piece); out.push(piece);"))?;
    let bad = r.optimized_collection("batch", p, &p.src, false)?;
    assert!(inspect(&p.src, &bad, true).unwrap_err().to_string().contains("differs from std"));
    Ok(())
}

#[test]
fn ignores_inherent_methods_other_iterators_and_owned_items() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = graph(
        tmp.path(),
        r#"
use std::ffi::{OsStr, OsString};
pub struct Parts;
impl Parts {pub fn from_iter(_:Vec<&OsStr>)->OsString{OsString::new()}}
pub fn local(v:Vec<&OsStr>)->OsString{Parts::from_iter(v)}
pub fn owned(v:Vec<OsString>)->OsString{OsString::from_iter(v)}
pub fn custom<'a>(v:impl Iterator<Item=&'a OsStr>)->OsString{OsString::from_iter(v)}
"#,
    )?;
    let r = Resolver::new(&g)?;
    let p = &g["batch"];
    let (rows, _) = inspect(&p.src, &r.discover("batch", p, &p.src)?, false)?;
    assert!(rows.is_empty());
    Ok(())
}
