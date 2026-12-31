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
