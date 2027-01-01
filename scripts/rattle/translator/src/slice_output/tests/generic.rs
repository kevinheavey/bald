use super::*;

const STORAGE: &str = r#"
use core::ops::{Deref, DerefMut, Index as Read, IndexMut as Write};
use core::slice::SliceIndex as Selector;
use core::cell::Cell;
pub struct List<'a,T,A>(pub Vec<T>,pub A,pub &'a Cell<u64>);
fn hit(c:&Cell<u64>, n:u64) { c.set(c.get()*10+n); }
impl<T,A> Deref for List<'_,T,A> {
    type Target = [T];
    fn deref(&self) -> &[T] { hit(self.2,3); self.0.as_slice() }
}
impl<T,A> DerefMut for List<'_,T,A> {
    fn deref_mut(&mut self) -> &mut [T] { hit(self.2,4); self.0.as_mut_slice() }
}
impl<'a,T,I:Selector<[T]>,A> Read<I> for List<'a,T,A> {
    type Output = I::Output;
    #[inline(always)]
    fn index(&self, index:I) -> &Self::Output {
        Read::index(&**self, index)
    }
}
impl<'a,T,I:Selector<[T]>,A> Write<I> for List<'a,T,A> {
    #[inline(always)]
    fn index_mut(&mut self, index:I) -> &mut Self::Output {
        Write::index_mut(&mut **self, index)
    }
}
fn owner<'a,'b>(s:&'a mut List<'b,u32,u8>) -> &'a mut List<'b,u32,u8> { hit(s.2,1); s }
fn slot(c:&Cell<u64>) -> usize { hit(c,2); 1 }
pub fn check() -> (u64,u32) {
    let log=Cell::new(0);
    let mut v=List(vec![1u32,2,3,4],0u8,&log);
    let n=owner(&mut v)[slot(&log)];
    owner(&mut v)[slot(&log)] = n+3;
    let parts=&mut owner(&mut v)[slot(&log)..3];
    parts[1]+=1;
    let part=&owner(&mut v)[..=slot(&log)];
    (log.get(),part[1]+v.0[2])
}
"#;

const CLIENT: &str = r#"
use core::cell::Cell;
use indexed::List;
fn main(){
    let (log,n)=indexed::check();
    assert_eq!(log,123124124123);
    assert_eq!(n,9);
    let local=Cell::new(0);
    let mut v=List(vec![1u32,2,3,4],0u8,&local);
    let p=v.0.as_ptr();
    let x=v[1];
    let y=&v[1..];
    assert_eq!(x,y[0]);
    let slice=&mut v[..];
    slice[2]=7;
    v[0..=1][1]=9;
    let s=&v[..3];
    assert_eq!(s[1],9);
    assert_eq!(s[2],7);
    assert_eq!(p,v.0.as_ptr());
    assert_eq!(local.get(),33443);
    println!("{log} {n} {}",local.get());
}
"#;

fn generate(root: &Path, dir: &Path, rattle: bool) -> Result<()> {
    let graph = Graph::from([("indexed".into(), package(dir, "indexed", STORAGE, &[])?)]);
    let r = Resolver::new(&graph)?;
    let p = &graph["indexed"];
    let (label, changes) = emit::generate(root, "indexed", p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|c| c["rule"] == "slice-valued indexing").unwrap();
    assert_eq!(report["borrowed_accessors"]["count"], 2);
    for proof in report["evidence"].as_array().unwrap() {
        assert_eq!(proof["uses"], 4);
        assert_eq!(proof["mir_calls"], 4);
        let operands = proof["dead_operands"].as_array().unwrap();
        assert_eq!(operands.len(), 4);
        for (role, n) in [("selector", 1), ("receiver", 1), ("reborrow", 2)] {
            assert_eq!(operands.iter().filter(|s| s["role"] == role).count(), n);
        }
    }
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(text.contains("::core::slice::SliceIndex<&'__rt_borrow mut [T]>"));
    assert!(text.contains("(&mut **self).get_mut(index)"));
    if rattle {
        let file = dir.join("client.rs");
        fs::write(&file, CLIENT)?;
        crate::compare::run_units(root, &[("indexed".into(), p, &label)], &file, Default::default(), dir, &r)?;
    }
    Ok(())
}

#[test]
fn delegated_brackets_preserve_rust_evaluation_order() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    generate(tmp.path(), tmp.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn delegated_brackets_run_under_rattle() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    generate(&crate::staging::workspace()?.0, tmp.path(), true)
}

// The view deliberately hides the first element. A substitution based
// on a field name, on Vec or on Deref would produce a different result.
const VIEWS: &str = r#"
use core::{cell::Cell,ops::{Index as At,IndexMut as AtMut}};
pub struct Window<'a,E,S>(pub Vec<E>,pub S,pub &'a Cell<u64>);
fn hit(c:&Cell<u64>,d:u64){c.set(10*c.get()+d);}
impl<E,S> Window<'_,E,S>{
    fn visible(&self)->&[E]{hit(self.2,3); &self.0[1..]}
    fn writable(&mut self)->&mut [E]{hit(self.2,4); &mut self.0[1..]}
}
impl<'a,E,K,S> At<K> for Window<'a,E,S> where [E]:At<K>, S:Copy {
    type Output=<[E] as At<K>>::Output;
    #[inline] fn index(&self,key:K)->&Self::Output{ At::index(self.visible(),key) }
}
impl<'a,E,K,S> AtMut<K> for Window<'a,E,S> where S:Copy, [E]:AtMut<K> {
    #[inline] fn index_mut(&mut self,key:K)->&mut Self::Output{ AtMut::index_mut(self.writable(),key) }
}
fn evaluate<'a,'b>(w:&'a mut Window<'b,u32,u16>)->&'a mut Window<'b,u32,u16>{hit(w.2,1); w}
fn select(c:&Cell<u64>)->usize{hit(c,2); 1}
pub fn check()->(u64,u32){
    let log=Cell::new(0);
    let mut w=Window(vec![95u32,7,11,13],0u16,&log);
    let n=evaluate(&mut w)[select(&log)];
    evaluate(&mut w)[select(&log)]=n+5;
    (log.get(),w.0[2])
}
"#;
const VIEW_CLIENT: &str = r#"
use core::cell::Cell;
use indexed::Window;
fn main(){
    let (log,n)=indexed::check();
    assert_eq!(log,123124);
    assert_eq!(n,16);
    let local=Cell::new(0);
    let mut w=Window(vec![99u32,1,2,3,4],0u16,&local);
    assert_eq!(w[0],1);
    let pair=&mut w[1..3];
    pair[0]=9;
    let two=&w[..=1];
    assert_eq!(two[1],9);
    assert_eq!(w.0[0],99);
    assert_eq!(local.get(),343);
    println!("{} {} {}",log,n,local.get());
}
"#;

fn views(root: &Path, dir: &Path, native: bool) -> Result<()> {
    let g = Graph::from([("indexed".into(), package(dir, "indexed", VIEWS, &[])?)]);
    let p = &g["indexed"];
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "indexed", p, &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|c| c["rule"] == "slice-valued indexing").unwrap();
    for mode in report["evidence"].as_array().unwrap() {
        assert_eq!(mode["impls"], 2);
        assert_eq!(mode["uses"], 2);
    }
    let text = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(text.contains("(self.visible()).get(key)"));
    assert!(text.contains("(self.writable()).get_mut(key)"));
    assert!(!text.contains("where [E]:At<K>"));
    if native {
        let file = dir.join("client.rs");
        fs::write(&file, VIEW_CLIENT)?;
        crate::compare::run_units(root, &[("indexed".into(), p, &label)], &file, Default::default(), dir, &r)?;
    }
    Ok(())
}

#[test]
fn retain_the_exact_view_when_the_bound_is_on_the_slice() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    views(tmp.path(), tmp.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn compare_shifted_slice_views_with_rust() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    views(&crate::staging::workspace()?.0, tmp.path(), true)
}

#[test]
fn reject_unknown_selectors_and_extra_effects_on_the_slice() -> Result<()> {
    let unresolved = r#"
pub fn unknown<'a,'b,E,S:Copy,K>(w:&'a Window<'b,E,S>,key:K)->&'a <[E] as At<K>>::Output
where [E]:At<K> { &w[key] }
"#;
    for (code, reason) in [
        (format!("{VIEWS}{unresolved}"), "SliceIndex"),
        (
            VIEWS.replace("At::index(self.visible(),key)", "hit(self.2,8); At::index(self.visible(),key)"),
            "unsupported slice output",
        ),
        (VIEWS.replace("self.writable(),key", "&mut self.0[..],key"), "slice accessor"),
    ] {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let g = Graph::from([("indexed".into(), package(root, "indexed", &code, &[])?)]);
        let e = emit::generate(root, "indexed", &g["indexed"], &BTreeMap::new(), &Resolver::new(&g)?).unwrap_err();
        ensure!(format!("{e:#}").contains(reason), "expected {reason}: {e:#}");
    }
    Ok(())
}

#[test]
fn refuse_a_free_function_with_non_type_parameters() -> Result<()> {
    let source = r#"
use core::ops::Index;
use core::slice::SliceIndex;
pub struct Table(pub Vec<u16>);
fn alternate<const N:usize,I:SliceIndex<[u16]>>(s:&[u16],k:I)->&I::Output{&s[k]}
impl<I:SliceIndex<[u16]>> Index<I> for Table {
    type Output=I::Output;
    fn index(&self,k:I)->&I::Output { alternate::<1,I>(&self.0,k) }
}
"#;
    let d = tempfile::tempdir()?;
    let root = d.path();
    let g = Graph::from([("indexed".into(), package(root, "indexed", source, &[])?)]);
    let e = emit::generate(root, "indexed", &g["indexed"], &BTreeMap::new(), &Resolver::new(&g)?).unwrap_err();
    ensure!(format!("{e:#}").contains("unsupported slice output impl indexed::Table::index"), "{e:#}");
    Ok(())
}

#[test]
fn cannot_replace_a_modified_selector_or_receiver() -> Result<()> {
    for source in [
        STORAGE.replace("Read::index(&**self, index)", "Read::index(&self.0[..], index)"),
        STORAGE.replace("Write::index_mut(&mut **self, index)", "hit(self.2,7); Write::index_mut(&mut **self, index)"),
    ] {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let graph = Graph::from([("indexed".into(), package(root, "indexed", &source, &[])?)]);
        let r = Resolver::new(&graph)?;
        let error = emit::generate(root, "indexed", &graph["indexed"], &BTreeMap::new(), &r).unwrap_err();
        let message = format!("{error:#}");
        ensure!(message.contains("slice accessor") || message.contains("unsupported slice output"), "{message}");
    }
    Ok(())
}
