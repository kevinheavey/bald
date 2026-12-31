use super::*;
use crate::{emit, graph::Graph};
const LIB: &str = r#"
fn item(a:usize,b:usize)->usize {a.wrapping_add(b)}
fn zero()->u32 { 11 }
pub fn read(f:fn(usize,usize)->usize)->usize { f as usize }
pub fn observe()->(bool,bool,bool,bool,usize) {
    let local=item;
    let addr=local as usize;
    let wide=zero as usize as u64;
    let a=item as usize;
    let p= &addr as *const usize as usize;
    (addr!=0, addr==read(item), a==addr, wide!=0 && p!=0, local(5,7))
}
"#;
const APP: &str = r#"
fn main(){
    let (a,b,c,d,n)=addresses::observe();
    assert!(a && b && c && d);
    assert_eq!(n,12);
    println!("{}", n);
}
"#;

fn graph(dir: &Path, lib: &str) -> Result<Graph> {
    let src = dir.join("lib");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), lib)?;
    Ok(Graph::from([("addresses".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

fn check(root: &Path, dir: &Path, strict: bool) -> Result<()> {
    let graph = graph(dir, LIB)?;
    let r = Resolver::new(&graph)?;
    let p = &graph["addresses"];
    let (label, edits) = emit::generate(root, "addresses", p, &BTreeMap::new(), &r)?;
    let sites = edits.iter().find(|c| c["rule"] == "function address").unwrap()["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 4);
    assert_eq!(sites.iter().filter(|s| s["reified"] == true).count(), 3);
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(text.contains("::core::ptr::fn_addr(local as fn(_, _) -> _)"));
    assert!(text.contains("::core::ptr::fn_addr(zero as fn() -> _) as u64"));
    assert!(text.contains("::core::ptr::fn_addr(f)"));
    assert!(text.contains("&addr as *const usize as usize"));
    if strict {
        let main = dir.join("driver.rs");
        fs::write(&main, APP)?;
        crate::compare::run_units(root, &[("addresses".into(), p, &label)], &main, Default::default(), dir, &r)?;
    }
    Ok(())
}

#[test]
fn only_function_pointers_and_reified_items() -> Result<()> {
    let d = tempfile::tempdir()?;
    check(d.path(), d.path(), false)
}

#[test]
#[ignore = "requires Rattle and Bazel"]
fn addresses_in_the_same_image() -> Result<()> {
    let d = tempfile::tempdir()?;
    check(&crate::staging::workspace()?.0, d.path(), true)
}

#[test]
fn unsupported_signatures_and_contexts() -> Result<()> {
    for (code, reason) in [
        ("extern \"C\" fn f(){} pub fn g()->usize {f as usize}", "function address signature"),
        ("unsafe fn f(){} pub fn g()->usize {f as usize}", "function address signature"),
        ("fn f(){} pub fn g()->usize {type Id=usize; f as Id}", "function address target"),
        ("fn f(){} macro_rules! m{()=>{f as usize}} pub fn g()->usize {m!()}", "expanded function address"),
        ("fn f(){} macro_rules! m{($e:expr)=>{$e}} pub fn g()->usize {m!(f as usize)}", "opaque macro"),
        (
            "fn f(){} #[cfg(test)]fn h(){} pub fn g()->usize {#[cfg(test)]let _=h as usize; f as usize}",
            "differ under cfg(test)",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let graph = graph(d.path(), code)?;
        let r = Resolver::new(&graph)?;
        let e = emit::generate(d.path(), "addresses", &graph["addresses"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{e:#}").contains(reason), "expected {reason}, got {e:#}");
        assert!(!d.path().join("bald_translated").exists());
    }
    Ok(())
}
