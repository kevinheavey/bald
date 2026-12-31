use super::*;
use crate::compare::fixture;

const ACTIVE: &str = r#"
#![deny(unused_imports)]
use std::ptr;
use std::mem::MaybeUninit;
use std::ops::{Deref,DerefMut};
pub trait Items {type Item;}
impl<T> Items for Vec<T> {type Item=T;}
pub struct Active<'a,A:Items> {
    storage:&'a mut [MaybeUninit<A::Item>],
    count:usize,
    visits:usize,
}
impl<'a,A:Items> Active<'a,A> {
    /// All slots must hold initialized values, transferred to this view.
    pub unsafe fn new(storage:&'a mut [MaybeUninit<A::Item>])->Self {
        let count=storage.len();
        Self{storage,count,visits:0}
    }
    pub fn visits(&self)->usize{self.visits}
    pub fn clear(&mut self){
        let items:*mut [A::Item]=&mut **self;
        self.count=0;
        unsafe{ptr::drop_in_place(items)};
    }
}
impl<A:Items> Deref for Active<'_,A> {
    type Target=[A::Item];
    fn deref(&self)->&[A::Item] {
        unsafe{core::slice::from_raw_parts(self.storage.as_ptr() as *const A::Item,self.count)}
    }
}
impl<A:Items> DerefMut for Active<'_,A> {
    fn deref_mut(&mut self)->&mut [A::Item] {
        self.visits+=1;
        unsafe{core::slice::from_raw_parts_mut(self.storage.as_mut_ptr() as *mut A::Item,self.count)}
    }
}
impl<A:Items> Drop for Active<'_,A>{
    fn drop(&mut self){self.clear()}
}
pub fn loan<'a,T:'a>(boxed:Box<[T]>)->&'a mut [T]{Box::leak(boxed)}
"#;
const BOTH: &str = r#"
use cleanup::{Active,loan};
use std::cell::Cell;
use std::mem::MaybeUninit;
struct Entry<'a>(&'a Cell<usize>,usize);
impl Drop for Entry<'_>{
    fn drop(&mut self){
        assert_eq!(self.0.get(),self.1);
        self.0.set(self.1+1);
    }
}
fn main(){
    for size in [0usize,1,2,3,16,17,64,65,4097] {
        let count=Cell::new(0usize);
        let mut values=Vec::new();
        for index in 0..size{values.push(MaybeUninit::new(Entry(&count,index)));}
        let boxed=values.into_boxed_slice();
        let before=boxed.as_ptr();
        let storage=loan(boxed);
        assert_eq!(storage.as_ptr(),before);
        assert_eq!(storage.len(),size);
        {
            let mut active=unsafe{Active::<Vec<Entry<'_>>>::new(storage)};
            assert_eq!(active.len(),size);
            active.clear();
            assert_eq!(active.visits(),1);
            assert_eq!(count.get(),size);
            assert!(active.is_empty());
            active.clear();
            assert_eq!(active.visits(),2);
        }
        assert_eq!(count.get(),size);
        // All entries have been destroyed. Reclaim only the storage.
        unsafe {drop(Vec::from_raw_parts(storage.as_mut_ptr(),size,size));}
        let mut zeros=Vec::new();
        for _ in 0..size{zeros.push(());}
        let view=loan(zeros.into_boxed_slice());
        assert_eq!(view.len(),size);
        unsafe{drop(Vec::from_raw_parts(view.as_mut_ptr(),size,size));}
    }
    println!("borrowed prefix and allocation transfer");
}
"#;
const PANIC: &str = r#"
use cleanup::Active;
use std::cell::Cell;
use std::mem::MaybeUninit;
struct Entry<'a>(&'a Cell<usize>,usize,usize);
impl Drop for Entry<'_>{
    fn drop(&mut self) {
        assert_eq!(self.0.get(),self.1);
        self.0.set(self.1+1);
        if self.1==self.2{panic!("one panic");}
    }
}
fn main(){
    std::panic::set_hook(Box::new(|_|{}));
    for fail in 0..17{
        let count=Cell::new(0);
        let mut values:Vec<_>=(0..17).map(|i| MaybeUninit::new(Entry(&count,i,fail))).collect();
        let mut active=unsafe{Active::<Vec<Entry<'_>>>::new(&mut values)};
        let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| active.clear()));
        assert!(result.is_err());
        assert_eq!(active.visits(),1);
        assert!(active.is_empty());
        drop(active);
        assert_eq!(count.get(),17);
    }
    println!("unwind safe");
}
"#;

fn compare(root: &Path, native: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let out = tmp.path();
    let g = graph(out, ACTIVE)?;
    let r = Resolver::new(&g)?;
    let p = &g["cleanup"];
    fs::write(p.src.join("unused.rs"), "pub const FILE:&str=file!();")?;
    let (label, edits) = emit::generate(root, "cleanup", p, &BTreeMap::new(), &r)?;
    let transfer = edits.iter().find(|e| e["rule"] == "boxed slice ownership").context("missing box handoff")?;
    let release = edits.iter().find(|e| e["rule"] == "slice destruction").context("missing prefix destruction")?;
    assert_eq!(transfer["sites"][0]["operation"], "_l");
    assert_eq!(release["unread_sources"], json!(["unused.rs"]));
    assert_eq!(transfer["unread_sources"], json!(["unused.rs"]));
    assert_eq!(release["destructors"], 1);
    assert_eq!(release["argument_reborrows"], 1);
    let expected = b"borrowed prefix and allocation transfer\n";
    let generated = root.join(label.trim_start_matches("//")).join("src/lib.rs");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, ACTIVE);
    if native {
        fixture::native_client(root, &label, BOTH, expected)?;
    } else {
        for file in [p.src.join("lib.rs"), generated] {
            fixture::rust_client(out, &file, "cleanup", BOTH, expected)?;
            fixture::rust_client(out, &file, "cleanup", PANIC, b"unwind safe\n")?;
        }
    }
    Ok(())
}

#[test]
fn transfers_the_allocation_and_unwinds_through_an_associated_element() -> Result<()> {
    compare(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn native_allocation_and_destructor_check() -> Result<()> {
    compare(&crate::staging::workspace()?.0, true)
}

#[test]
fn wrapping_a_temporary_could_shorten_its_lifetime() -> Result<()> {
    let text = "pub fn f() {let p:*mut [u8]=&mut *Box::<[u8]>::from([1,2]);unsafe{core::ptr::drop_in_place(p)}}";
    let tmp = tempfile::tempdir()?;
    let g = graph(tmp.path(), text)?;
    let p = &g["cleanup"];
    let r = Resolver::new(&g)?;
    for test in [false, true] {
        let records = r.discover_mode("cleanup", p, &p.src, test)?;
        assert!(plan(&p.src, &records)?.is_empty());
        assert!(!records.lines().any(|row| row.starts_with("detach_place\t")));
    }
    Ok(())
}

#[test]
fn rejects_changed_dereference_evidence() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let f = root.join("lib.rs");
    fs::write(&f, "012345")?;
    let mut expected = Expected::default();
    expected.places.insert((f.clone(), 3), (f.clone(), 0));
    let before = format!("detach_place\t{}:0\tfingerprint\n", f.display());
    let after = format!("detached_place\t{}:3\tfingerprint\n", f.display());
    check(root, &expected, &before, &after)?;
    for bad in [String::new(), after.replace(":3", ":2"), after.replace("fingerprint", "other"), after.repeat(2)] {
        assert!(check(root, &expected, &before, &bad).is_err());
    }
    Ok(())
}

#[test]
fn test_only_module_is_still_location_sensitive() -> Result<()> {
    let d = tempfile::tempdir()?;
    let g = graph(d.path(), &format!("{ACTIVE}\n#[cfg(test)] mod extra;"))?;
    let p = &g["cleanup"];
    fs::write(p.src.join("extra.rs"), "pub const PATH:&str=file!();")?;
    let r = Resolver::new(&g)?;
    let failure = emit::generate(d.path(), "cleanup", p, &BTreeMap::new(), &r).unwrap_err();
    let text = format!("{failure:#}");
    ensure!(text.contains("location-dependent source") && text.contains("extra.rs"), "{text}");
    Ok(())
}
