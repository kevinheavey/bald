use super::*;
use crate::graph::Graph;
use std::process::Command;

const VIEWS: &str = r#"
use std::ptr::{from_mut as address,from_ref};
use core::mem::MaybeUninit as Slot;
#[inline(always)]
pub fn shared<T>(s:&[T])->&[Slot<T>] {
    let p=from_ref(s) as *const [Slot<T>];
    unsafe { &*p }
}
pub unsafe fn init<T>(slice:&[Slot<T>])->&[T] {
    let data=from_ref(slice) as *const [T];
    unsafe { &*data }
}
pub unsafe fn write<T>(s:&mut[T])->&mut[Slot<T>] {
    let p=address(s) as *mut [Slot<T>];
    // SAFETY: same shape and exclusively borrowed.
    unsafe { &mut *p }
}
pub unsafe fn restore<T>(s:&mut[Slot<T>])->&mut[T] {
    let p=address(s) as *mut [T];
    unsafe { &mut *p }
}
"#;

fn stage(root: &Path, source: &str) -> Result<(String, Value)> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    let graph =
        Graph::from([("views".into(), Package { src: src.clone(), edition: "2024".into(), ..Default::default() })]);
    let r = Resolver::new(&graph)?;
    let p = &graph["views"];
    let records = r.discover("views", p, &src)?;
    let edit = apply(&src, "views", p, &r, &records)?;
    Ok((fs::read_to_string(src.join("lib.rs"))?, edit))
}

#[test]
fn size_pointer_validity_and_mutation() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let (code, report) = stage(root, VIEWS)?;
    assert_eq!(report["sites"].as_array().unwrap().len(), 4);
    assert!(code.contains("// SAFETY: same shape") && code.contains("#[inline(always)]"));
    assert!(!code.contains("use std::ptr"));
    let main = r#"
fn test<T:Copy+PartialEq>(values:&mut [T],last:T) {
    let n=values.len();
    let p=values.as_ptr();
    let repr=shared(values);
    assert!(repr.as_ptr().cast::<T>()==p && repr.len()==n);
    assert!(unsafe{init(repr)}==values);
    let slots=unsafe{write(values)};
    assert!(slots.as_ptr().cast::<T>()==p && slots.len()==n);
    if n!=0 {slots[n-1].write(last);}
    let back=unsafe{restore(slots)};
    assert!(back.as_ptr()==p && back.len()==n);
    assert!(n==0||back[n-1]==last);
}
#[repr(align(64))]
#[derive(Clone,Copy,PartialEq)]
struct Aligned(u64);
fn main(){
    test(&mut [],37u32);
    test(&mut [();9],());
    test(&mut [Aligned(1);4],Aligned(2));
    let mut a=[1u8,2,3,4,5];
    test(&mut a[1..4],8);
    assert_eq!(a,[1,2,3,8,5]);
}
"#;
    for src in [VIEWS, &code] {
        let file = root.join("example.rs");
        fs::write(&file, format!("{src}\n{main}"))?;
        let exe = root.join("run");
        ensure!(
            Command::new("rustc")
                .args(["--edition", "2024", "-Dwarnings", "-O"])
                .arg(file)
                .arg("-o")
                .arg(&exe)
                .status()?
                .success()
        );
        ensure!(Command::new(&exe).status()?.success());
    }
    Ok(())
}

#[test]
fn refuse_ambiguous_or_unchecked_views() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let view = r#"
pub unsafe fn read<T>(s:&[std::mem::MaybeUninit<T>])->&[T] {
    let p=std::ptr::from_ref(s) as *const [T];
    unsafe { &*p }
}"#;
    for (input, reason) in [
        (format!("#[cfg(not(test))] {view}"), "cfg(test)"),
        (view.replace("unsafe fn read", "fn read"), "slice views"),
        (view.replace("let p=", "let _=s.len(); let p="), "slice views"),
        (view.replace("std::ptr::from_ref", "address") + "\nfn address<T>(s:&[T])->*const[T]{s}", "slice views"),
        (view.replace("let p=", "let p=/* don't erase */"), "nested tokens"),
        (view.to_owned() + "\nconst _:u32=line!();", "location-dependent"),
        (view.to_owned() + "\nconst __rattle_view_len:usize=1;", "collision"),
    ] {
        let err = stage(root, &input).unwrap_err();
        assert!(format!("{err:#}").contains(reason), "{err:#}");
    }
    Ok(())
}
