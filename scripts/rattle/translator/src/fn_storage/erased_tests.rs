use super::*;
use crate::{
    compare::fixture::{native_client, rust_client},
    graph::Graph,
};
const INPUT: &str = r#"#![deny(unused_unsafe)]
use core::ffi::c_void;
pub type Slot<'a>=Box<dyn FnMut()->isize + 'a>;

pub fn invoke(cb:&mut Slot<'_>)->i32 {
    extern "C" fn dispatch(p:*mut Slot)->i32 {
        let f=unsafe{&mut *p};
        f() as i32
    }
    let f=unsafe {
        core::mem::transmute::<
            extern "C" fn(*mut Box<dyn FnMut()->isize>)->i32,
            extern "C" fn(*mut c_void)->i32,
        >(dispatch as extern "C" fn(*mut Box<dyn FnMut()->isize>)->i32)
    };
    f(cb as *mut Slot as *mut c_void)
}"#;
const CLIENT: &str = r#"fn main(){
    let mut n:isize=26;
    {
        let mut run:rebind::Slot<'_>=Box::new(||{n+=8;n});
        assert_eq!(rebind::invoke(&mut run),34);
        assert_eq!(rebind::invoke(&mut run),42);
    }
    println!("{}",n);
}"#;

fn package(tmp: &Path, text: &str) -> Result<Package> {
    let src = tmp.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2021".into(), ..Default::default() })
}
fn build(tmp: &Path, out: &Path) -> Result<(PathBuf, PathBuf, String)> {
    let p = package(tmp, INPUT)?;
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let (label, edits) = crate::emit::generate(out, "rebind", &p, &BTreeMap::new(), &r)?;
    let entry =
        edits.iter().find(|e| e["rule"] == "C callback object lifetimes").context("missing callback lifetime")?;
    assert_eq!(entry["sites"].as_array().unwrap().len(), 1);
    assert_eq!(entry["checked"], json!(["library", "test"]));
    let src = out.join(label.trim_start_matches("//")).join("src/lib.rs");
    let text = fs::read_to_string(&src)?;
    assert_eq!(text.matches("for<'__bald_callback>").count(), 2);
    assert_eq!(text.matches(" + '__bald_callback").count(), 2);
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    Ok((p.src.join("lib.rs"), src, label))
}
#[test]
fn reify_borrowed_closure_before_erasure() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (a, b, _) = build(tmp.path(), tmp.path())?;
    for src in [a, b] {
        rust_client(tmp.path(), &src, "rebind", CLIENT, b"42\n")?;
    }
    Ok(())
}

#[test]
#[ignore = "requires native Rattle and Bazel"]
fn invoke_a_borrowing_callback_twice() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let tmp = tempfile::tempdir()?;
    let (_, _, label) = build(tmp.path(), &root)?;
    native_client(&root, &label, CLIENT, b"42\n")
}
#[test]
fn require_the_actual_higher_ranked_callback_and_intrinsic() -> Result<()> {
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let pointer = r#"extern "C" fn(*mut Box<dyn FnMut()->isize>)->i32"#;
    let bound = r#"for<'env> extern "C" fn(*mut Box<dyn FnMut()->isize+'env>)->i32"#;
    let forged = INPUT.replace("core::mem::transmute", "transmute");
    for (source, already_bound) in [
        (INPUT.replace("dispatch(p:*mut Slot)", "dispatch(p:*mut Slot<'static>)"), false),
        (INPUT.replace(pointer, bound), true),
        (INPUT.replace("*mut c_void", "*mut u8"), false),
        (format!("{forged}\nunsafe fn transmute<A,B>(_:A)->B{{unimplemented!()}}"), false),
    ] {
        let tmp = tempfile::tempdir()?;
        let p = package(tmp.path(), &source)?;
        let facts = r.discover("rebind", &p, &p.src)?;
        assert!(!erased::candidate(&facts));
        assert_eq!(facts.lines().any(|l| l.starts_with("erased_callback\t")), already_bound);
    }
    Ok(())
}

#[test]
fn refuse_configuration_dependent_or_implicit_type_arguments() -> Result<()> {
    let g = Graph::new();
    let r = Resolver::new(&g)?;
    let implicit = INPUT.replacen(r#"extern "C" fn(*mut Box<dyn FnMut()->isize>)->i32,"#, "_,", 1);
    for (source, reason) in [
        (INPUT.replace("pub fn invoke", "#[cfg(not(test))] pub fn invoke"), "callback casts differ"),
        (implicit, "expected C function with a raw pointer"),
    ] {
        let tmp = tempfile::tempdir()?;
        let p = package(tmp.path(), &source)?;
        let err = crate::emit::generate(tmp.path(), "rebind", &p, &BTreeMap::new(), &r).unwrap_err();
        assert!(format!("{err:#}").contains(reason), "{err:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, source);
    }
    Ok(())
}
