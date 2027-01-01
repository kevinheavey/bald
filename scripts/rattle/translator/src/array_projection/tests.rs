use super::*;
use crate::{emit, graph::Graph};

const PROVIDER: &str = r#"
use core::ops::{Index,IndexMut,Range};
pub trait Capacity {
    type Buffer<X>: Index<usize> + IndexMut<usize> + Index<Range<usize>> + IndexMut<Range<usize>>;
}
pub struct Pair;
pub struct Empty;
impl Capacity for Pair { type Buffer<X>=[X;2]; }
impl Capacity for Empty { type Buffer<X>=[X;0]; }
pub struct Owned<E,C:Capacity>(pub C::Buffer<E>);
impl<E,C,const M:usize> From<[E;M]> for Owned<E,C> where C:Capacity<Buffer<E>=[E;M]> {
    fn from(input:[E;M])->Self { Owned(input) }
}
impl<E,C,const M:usize> Owned<E,C> where C:Capacity<Buffer<E>=[E;M]> {
    pub fn elements(&self)-> &[E;M] { &self.0 }
    pub fn change(&mut self)-> &mut [E;M] { &mut self.0 }
    pub fn unwrap(self)-> [E;M] { self.0 }
    pub fn equal(&self,other:&[E;M])->bool where E:PartialEq { self.0.eq(other) }
}
impl<E,C:Capacity> Owned<E,C>{
    pub const fn one(e:&E)->&[E;1] { core::array::from_ref(e) }
    pub const fn one_mut(e:&mut E)->&mut [E;1] { core::array::from_mut(e) }
    pub const fn length(a:usize,b:usize)->usize{ a.checked_mul(b).expect("size overflow") }
}
"#;

const CLIENT: &str = r#"
use capacity::{Owned,Pair,Empty};
fn main(){
    let first=vec![13u32,5];
    let ptr=first.as_ptr();
    let mut storage=Owned::<Vec<u32>,Pair>::from([first,vec![8u32]]);
    assert_eq!(storage.elements()[0].as_ptr(),ptr);
    storage.change()[0][1]=29;
    assert!(storage.equal(&[vec![13u32,29],vec![8u32]]));
    let data=storage.unwrap();
    assert_eq!(data[0].as_ptr(),ptr);
    assert_eq!(data[0][1],29);
    let none=Owned::<Vec<u32>,Empty>::from([]);
    assert!(none.elements().is_empty());
    let mut value=5u32;
    Owned::<u32,Pair>::one_mut(&mut value)[0]=88;
    assert_eq!(Owned::<u32,Pair>::one(&value)[0],88);
    const SIZE:usize=Owned::<u32,Pair>::length(6,7);
    println!("{} {} {}",data[0][1],value,SIZE);
}
"#;

fn package(dir: &Path, text: &str) -> Result<Graph> {
    let src = dir.join("capacity");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    let p = Package { src, edition: "2024".to_string(), ..Default::default() };
    Ok(Graph::from([("capacity".into(), p)]))
}

fn compare(root: &Path, dir: &Path, native: bool) -> Result<()> {
    let g = package(dir, PROVIDER)?;
    let p = &g["capacity"];
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "capacity", p, &BTreeMap::new(), &r)?;
    let item =
        changes.iter().find(|item| item["rule"] == "array storage projections").context("no array projection")?;
    assert_eq!(item["families"]["::Capacity"]["array_implementations"], 2);
    let sites = item["sites"].as_array().unwrap();
    for op in ["lend", "lend_mut", "load", "store"] {
        ensure!(sites.iter().any(|site| site["operation"] == op), "missing {op}");
    }
    let body = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(body.contains("Storage<E, Stored = [E;M]>"));
    assert!(body.contains("::lend(&self.0).eq(other)"));
    assert_eq!(body.matches("::core::slice::from_").count(), 2);
    ensure!(fs::read_to_string(p.src.join("lib.rs"))? == PROVIDER, "changed provider");
    if native {
        // Bounds on generic associated types are outside the theorem
        // checker's current subset. Compare the actual linked programs
        // with the explicitly unproved test driver.
        let expected = b"29 88 42\n";
        crate::compare::fixture::rust_graph_client(&g, &r, "capacity", CLIENT, expected)?;
        crate::compare::fixture::native_client(root, &label, CLIENT, expected)?;
    }
    Ok(())
}

#[test]
fn ignore_const_and_lifetime_arguments_on_unrelated_projections() -> Result<()> {
    let source = r#"
pub trait Family { type Const<const N:usize>;type Ref<'a>; }
pub struct Outside<C>(pub C);
impl<C:Family<Const<1>=[u8;8]>> Outside<C> {}
impl<C:Family<Ref<'static>=[u8;8]>> Outside<C> {}
"#;
    let dir = tempfile::tempdir()?;
    let g = package(dir.path(), source)?;
    let r = Resolver::new(&g)?;
    let p = &g["capacity"];
    for test in [false, true] {
        let input = r.discover_mode("capacity", p, &p.src, test)?;
        assert!(records(&input)?.is_empty());
    }
    Ok(())
}

#[test]
fn reexport_checks_the_changed_metadata_without_a_local_rewrite() -> Result<()> {
    let d = tempfile::tempdir()?;
    let root = d.path();
    let mut graph = package(root, PROVIDER)?;
    let src = root.join("through");
    let source = "pub use capacity::Owned;";
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    graph.insert(
        "through".into(),
        Package { src, edition: "2024".into(), deps: BTreeSet::from(["capacity".into()]), ..Default::default() },
    );
    let r = Resolver::new(&graph)?;
    let (provider, _) = emit::generate(root, "capacity", &graph["capacity"], &BTreeMap::new(), &r)?;
    let labels = BTreeMap::from([("capacity".into(), provider)]);
    let (label, changes) = emit::generate(root, "through", &graph["through"], &labels, &r)?;
    let check = changes.iter().find(|c| c["rule"] == "array storage dependency").context("missing dependency check")?;
    assert_eq!(check["classification"], "evidence");
    assert_eq!(check["sites"], json!([]));
    let out = root.join(label.trim_start_matches("//"));
    assert_eq!(fs::read_to_string(out.join("src/lib.rs"))?, source);
    assert_eq!(serde_json::from_slice::<Value>(&fs::read(out.join(MANIFEST))?)?, json!({}));
    Ok(())
}

#[test]
fn bind_equalities_to_the_actual_projected_field() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    compare(tmp.path(), tmp.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn move_noncopy_arrays_and_reborrow_the_same_allocation() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    compare(&crate::staging::workspace()?.0, tmp.path(), true)
}

#[test]
fn reject_alternative_storage_untracked_moves_and_conditional_domains() -> Result<()> {
    for (code, reason) in [
        (format!("{PROVIDER}\npub struct Heap;impl Capacity for Heap{{type Buffer<X>=Vec<X>;}}"), "unverified storage"),
        (PROVIDER.replace("{ self.0 }", "{ let values=self.0; values }"), "unsupported array field use"),
        (
            format!(
                "{PROVIDER}\n#[cfg(test)]pub struct Test;#[cfg(test)]impl Capacity for Test{{ type Buffer<X>=[X;8]; }}"
            ),
            "differ between library and tests",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let g = package(root, &code)?;
        let r = Resolver::new(&g)?;
        let err = emit::generate(root, "capacity", &g["capacity"], &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "expected {reason}: {err:#}");
    }
    Ok(())
}
