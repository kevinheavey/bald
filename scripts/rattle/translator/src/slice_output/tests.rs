use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

mod element_ids;
mod generic;
mod locations;

const LIB: &str = r#"#![deny(unused_imports)]
use std::ops::{Index as Select,IndexMut as Update};
pub struct Rows<T>(pub Vec<T>);
impl<T> Select<usize> for Rows<T>{
    type Output=[T];
    #[inline] fn index(&self,i:usize)->&Self::Output{&self.0[2*i..2*i+2]}
}
impl<T> Update<usize> for Rows<T>{
    #[inline] fn index_mut(&mut self,i:usize)->&mut Self::Output{&mut self.0[2*i..2*i+2]}
}
#[cfg(test)] mod tests{
    use super::Rows;
    #[test] fn get_and_modify(){
        let mut m=Rows(vec![1,2,3,4]);
        assert_eq!(&m[1],&[3,4]);
        assert!(m[0].len()==2);
        m[1][0]=12;
        assert_eq!(m[1][0],12);
    }
}
"#;
const USER: &str = r#"
use facade::Matrix;
pub fn revise(x:&mut Matrix<u32>,i:usize,n:u32)->u32{
    let old=x[i][1];
    x[i][1]=n;
    old
}
pub fn untouched(x:&Vec<Vec<u32>>)->u32{x[1][0]}
pub struct Local(pub u32);
impl Local{pub fn index(&self)->u32{self.0}}
"#;
const APP: &str = r#"
fn row(counter:&mut usize)->usize{let old=*counter;*counter+=1;old}
fn main(){
    let mut m=facade::Matrix(vec![1,2,3,4]);
    let mut count=0;
    assert_eq!(reader::revise(&mut m,0,71),2);
    let before=m.0.as_ptr();
    m[row(&mut count)][1]=45;
    assert_eq!(count,1);
    assert_eq!(&m[0],&[1,45]);
    let owned=&mut m[row(&mut count)];
    owned[1]=12;
    assert_eq!(count,2);
    assert_eq!(before,m.0.as_ptr());
    assert_eq!(m[1][1],12);
    assert_eq!(reader::Local(19).index(),19);
    assert_eq!(reader::untouched(&vec![vec![],vec![32]]),32);
    println!("rows {:?}",m.0);
}
"#;

fn package(root: &Path, name: &str, code: &str, deps: &[&str]) -> Result<Package> {
    let src = root.join(name);
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    Ok(Package {
        src,
        edition: "2024".into(),
        deps: deps.iter().map(|s| s.to_string()).collect(),
        ..Default::default()
    })
}

#[test]
fn alias_reexport_place_order_and_storage() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let graph = Graph::from([
        ("arrays".into(), package(root, "arrays", LIB, &[])?),
        ("facade".into(), package(root, "facade", "pub use arrays::Rows as Matrix;", &["arrays"])?),
        ("reader".into(), package(root, "reader", USER, &["facade"])?),
    ]);
    let r = Resolver::new(&graph)?;
    let mut labels = BTreeMap::new();
    let mut staged = BTreeMap::new();
    for id in ["arrays", "facade", "reader"] {
        let (label, edits) = emit::generate(root, id, &graph[id], &labels, &r)?;
        let folder = root.join(label.trim_start_matches("//"));
        assert_eq!(
            serde_json::from_slice::<Owners>(&fs::read(folder.join(MANIFEST))?)?,
            Owners::from(["arrays::Rows".into()])
        );
        let proof = edits.iter().find(|e| e["rule"] == "slice-valued indexing").unwrap();
        if id == "arrays" {
            assert_eq!(proof["evidence"][1]["uses"], 4);
            assert_eq!(proof["assertions"].as_array().unwrap().len(), 1);
            assert_eq!(proof["imports"].as_array().unwrap().len(), 1);
        }
        staged.insert(id, folder.join("src"));
        labels.insert(id.to_string(), label);
    }
    let source = fs::read_to_string(staged["reader"].join("lib.rs"))?;
    assert!(source.contains("x[1][0]") && source.contains("pub fn index(&self)"));
    for transformed in [false, true] {
        let output = root.join(if transformed { "new" } else { "old" });
        fs::create_dir(&output)?;
        let search = format!("dependency={}", output.display());
        let mut deps = Vec::<String>::new();
        let command = |deps: &[String]| {
            let mut c = Command::new("rustc");
            c.args(["--edition=2024", "-Dwarnings", "-L", &search]);
            for a in deps {
                c.arg("--extern").arg(a);
            }
            c
        };
        for name in ["arrays", "facade", "reader"] {
            let source = if transformed { &staged[name] } else { &graph[name].src };
            let lib = output.join(format!("lib{name}.rlib"));
            let args = ["--crate-type=lib", "--crate-name", name];
            ensure!(command(&deps).args(args).arg(source.join("lib.rs")).arg("-o").arg(&lib).status()?.success());
            if name == "arrays" {
                let runner = output.join("runner");
                ensure!(
                    command(&deps).arg("--test").arg(source.join("lib.rs")).arg("-o").arg(&runner).status()?.success()
                );
                ensure!(Command::new(runner).status()?.success());
            }
            deps.push(format!("{name}={}", lib.display()));
        }
        deps.remove(0);
        let client = output.join("src");
        fs::create_dir(&client)?;
        let main = client.join("main.rs");
        fs::write(&main, APP)?;
        if transformed {
            let linked = [("facade", labels["facade"].as_str()), ("reader", labels["reader"].as_str())];
            let report = crate::forward::client(root, &linked, &deps, &search, &client, &r)?;
            assert_eq!(report.slice_output.unwrap()["evidence"][0]["uses"], 4);
        }
        let exe = output.join("client");
        ensure!(command(&deps).arg(main).arg("-o").arg(&exe).status()?.success());
        let result = Command::new(exe).output()?;
        ensure!(result.status.success() && result.stderr.is_empty());
        assert_eq!(result.stdout, b"rows [1, 45, 3, 12]\n");
    }
    Ok(())
}

#[test]
fn refuses_unsupported_or_ambiguous_indexing() -> Result<()> {
    for (extra, reason) in [
        ("pub fn explicit(a:&Rows<u32>)->&[u32]{std::ops::Index::index(a,0)}", "explicit Index reference"),
        ("pub fn named(a:&Rows<u32>)->&[u32]{a.index(0)}", "unsupported slice output call"),
        ("pub fn __bald_row_index(){}", "helper name collision"),
        ("macro_rules! view { ($e:expr)=>{&$e} } pub fn f(a:&Rows<u32>)->&[u32]{view!(a[0])}", "opaque macro"),
        (
            "#[cfg(test)] type Active=Vec<Vec<u32>>; #[cfg(not(test))] type Active=Rows<u32>;
          pub fn first(rows:&Active)->u32{rows[0][0]}",
            "changes under cfg(test)",
        ),
        (
            "pub fn take<R:Select<usize,Output=[u8]>>(r:&R)->&[u8]{&r[0]}
          pub fn call(r:&Rows<u8>)->&[u8]{take(r)}",
            "Index<usize>",
        ),
    ] {
        let d = tempfile::tempdir()?;
        let p = package(d.path(), "input", &format!("{LIB}\n{extra}"), &[])?;
        let graph = Graph::from([("input".into(), p)]);
        let r = Resolver::new(&graph)?;
        let error = emit::generate(d.path(), "input", &graph["input"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{error:#}").contains(reason), "expected {reason}, got {error:#}");
        assert!(!d.path().join("bald_translated").exists());
    }
    Ok(())
}

#[test]
fn rejects_changes_to_method_bodies_or_panic_text() -> Result<()> {
    let d = tempfile::tempdir()?;
    let src = d.path();
    let old =
        Scan { mir: "fn demo() {\n    _1 = const \"x\";\n    _2 = const 2_usize;\n}\n".into(), ..Default::default() };
    for altered in [old.mir.replace("\"x\"", "\"y\""), old.mir.replace("2_usize", "3_usize")] {
        let other = Scan { mir: altered, ..Default::default() };
        assert!(verify::compare(&old, &other).is_err());
    }
    let raw = "impl\tinput::Rows\tindex\ttrue\texpanded\tHASH\nslice-output-complete\nabc";
    assert!(Scan::parse(src, &Owners::new(), raw, false).is_err());
    Ok(())
}

#[test]
fn operand_storage_needs_both_compiler_facts_and_identical_operations() -> Result<()> {
    let code = |line, mode| {
        let marker = "        StorageDead(_2);";
        let access = "        _1 = copy (*_3);";
        let (a, b) = if line == 1 { (marker, access) } else { (access, marker) };
        let key = (0, "_2".to_owned(), "d::Rows".to_owned(), "index".to_owned(), mode);
        Scan {
            mir: format!("fn example() {{\n{a}\n{b}\n        drop(_4);\n}}\n"),
            dead: BTreeMap::from([(key, line)]),
            ..Default::default()
        }
    };
    let old = code(1, 0);
    assert_eq!(verify::compare(&old, &code(2, 0))?["dead_operands"][0]["role"], "receiver");
    let mut missing = code(2, 0);
    missing.dead.clear();
    assert!(verify::compare(&old, &missing).is_err());
    assert!(verify::compare(&old, &code(2, 1)).is_err());
    for (before, after) in [("copy", "move"), ("drop(_4);", ""), ("Dead", "Live"), ("Dead(_2)", "Dead(_3)")] {
        let mut new = code(2, 0);
        new.mir = new.mir.replace(before, after);
        assert!(verify::compare(&old, &new).is_err());
    }
    Ok(())
}

const MACROS: &str = r#"
pub trait RowEq<R> {fn same(&self, rhs:&R)->bool;}
macro_rules! compare {
    ($left:ty,$right:ty) => {
        impl RowEq<$right> for $left {
            #[inline(always)]
            fn same(&self,rhs:&$right)->bool { self[0] == rhs[0] }
        }
    }
}
compare!{Rows<u32>,Rows<u32>}
compare!{Rows<u32>,Vec<Vec<u32>>}
compare!{Vec<Vec<u32>>,Rows<u32>}
"#;

#[test]
fn local_impl_macros_keep_distinct_bracket_resolution() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let source = format!("{LIB}\n{MACROS}");
    let input = package(root, "input", &source, &[])?;
    let graph = Graph::from([("input".into(), input)]);
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(root, "input", &graph["input"], &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|c| c["rule"] == "slice-valued indexing").unwrap();
    assert_eq!(report["expanded_impls"].as_array().unwrap().len(), 3);
    assert_eq!(report["evidence"][0]["uses"], 4);
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(text.contains("fn same(&self,rhs:&$right)->bool { self[0] == rhs[0] }"));
    assert_eq!(text.matches(".__bald_row_index(").count(), 7);
    Ok(())
}

#[test]
fn multi_item_macro_must_not_lose_other_items() -> Result<()> {
    let d = tempfile::tempdir()?;
    let use_once =
        MACROS.split_once("compare!{").unwrap().0.replace("impl RowEq", "pub struct AlsoExported; impl RowEq");
    let input = package(d.path(), "input", &format!("{LIB}\n{use_once}compare!{{Rows<u32>,Rows<u32>}}"), &[])?;
    let graph = Graph::from([("input".into(), input)]);
    let r = Resolver::new(&graph)?;
    let error = emit::generate(d.path(), "input", &graph["input"], &BTreeMap::new(), &r).unwrap_err();
    ensure!(format!("{error:#}").contains("must generate one item"), "{error:#}");
    assert!(!d.path().join("bald_translated").exists());
    Ok(())
}
