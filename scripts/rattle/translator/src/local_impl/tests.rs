use super::*;
use crate::graph::Graph;

fn check(code: &str) -> Result<(String, Vec<Value>)> {
    let temp = tempfile::tempdir()?;
    let src = temp.path().join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), code)?;
    let pkg = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let g = Graph::from([("local_trial".into(), pkg)]);
    let r = Resolver::new(&g)?;
    let rows = r.discover("local_trial", &g["local_trial"], &src)?;
    let changes = if rows.lines().any(|x| x == "local_impl_candidate") {
        apply(&src, "local_trial", &g["local_trial"], &r)?
    } else {
        vec![]
    };
    Ok((fs::read_to_string(src.join("lib.rs"))?, changes))
}

const SOURCE: &str = r#"
use core::ffi::c_void as Void;
pub fn access(input:*mut Void)->*mut Void{
    mod cache {
        use core::sync::atomic::{AtomicPtr,Ordering};
        pub(super) struct Entry<V>(AtomicPtr<V>);
        impl<V> Entry<V> {
            pub const fn new()->Self { Self(AtomicPtr::new(core::ptr::null_mut())) }
            fn write<T>(&self, f:impl FnOnce()->Result<*mut V,T>)->Result<*mut V,T>{
                let p=f()?;
                self.0.store(p,Ordering::Release);
                Ok(p)
            }
            #[inline]
            pub fn get(&self, f:impl FnOnce()->*mut V)->*mut V{
                let ptr=self.0.load(Ordering::Acquire);
                if !ptr.is_null(){return ptr}
                let Ok(p): Result<_,core::convert::Infallible>=self.write(||Ok(f()));
                p
            }
        }
    }
    static SLOT:cache::Entry<Void>=cache::Entry::new();
    SLOT.get(||input)
}
"#;

#[test]
fn instantiate_only_the_private_methods() -> Result<()> {
    let (text, changes) = check(SOURCE)?;
    assert_eq!(changes.len(), 1);
    assert_eq!(changes[0]["paths"], 5);
    assert!(text.contains("struct Entry<V>(AtomicPtr<V>)"));
    assert!(text.contains("impl Entry<::core::ffi::c_void>"));
    assert!(text.contains("self.0.store(p,Ordering::Release)"));
    assert!(text.contains("self.0.load(Ordering::Acquire)"));
    assert!(text.contains("fn write<T>"));
    assert!(text.contains("SLOT.get(||input)"));
    Ok(())
}

#[test]
fn no_specialization_for_nonlocal_mixed_or_indirect_types() -> Result<()> {
    let call = "SLOT.get(||input)";
    let uses = "let _ = cache::Entry::<u8>::new();";
    for input in [
        SOURCE.replace("use core::ffi::c_void as Void;", "type Void=u8;"),
        SOURCE.replace("use core::ffi::c_void as Void;", "pub struct Void;"),
        SOURCE.replace(call, &format!("{uses} {call}")),
        SOURCE.replace(call, "let _ = cache::Entry::<u32>::new as fn()->_; SLOT.get(||input)"),
        SOURCE.replace(call, "macro_rules! read { () => {SLOT.get(||input)} } read!()"),
        SOURCE.replace(call, "fn another<V>() {let _=cache::Entry::<V>::new();} SLOT.get(||input)"),
        SOURCE.replace(call, "impl cache::Entry<u16> { fn second(){} } SLOT.get(||input)"),
        r#"pub struct Handle<T>(pub *mut T);
           impl<T> Handle<T>{ pub fn new(p:*mut T)->Self{Self(p)} }
           pub fn example(p:*mut core::ffi::c_void)->Handle<core::ffi::c_void>{Handle::new(p)}"#
            .to_owned(),
    ] {
        let (text, changes) = check(&input)?;
        assert!(changes.is_empty(), "{input}");
        assert_eq!(text, input);
    }
    Ok(())
}

#[test]
fn incomplete_inputs_are_refused() {
    for (code, why) in [
        (
            SOURCE.replace("SLOT.get(||input)", "#[cfg(test)] let _=cache::Entry::<u8>::new(); SLOT.get(||input)"),
            "missing local implementation evidence",
        ),
        (SOURCE.replace("let p=f()?;", "let _=stringify!(V); let p=f()?;"), "unaccounted local"),
        (SOURCE.replace("let p=f()?;", "#[cfg(any())] let _: *mut V; let p=f()?;"), "unaccounted local"),
        (SOURCE.replace("let p=f()?;", "let _=line!(); let p=f()?;"), "location-dependent"),
        (SOURCE.replace("let p=f()?;", "fn nested(){} let p=f()?;"), "unaccounted local"),
        (SOURCE.replace("impl<V>", "impl<V: Sized>"), "constrained local"),
    ] {
        let e = check(&code).unwrap_err();
        assert!(format!("{e:#}").contains(why), "expected {why}: {e:#}");
    }
}

#[test]
fn changed_method_target_ordering_or_void_reference_is_rejected() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path();
    let file = src.join("lib.rs");
    fs::write(&file, "impl")?;
    let name = file.display();
    let old = format!(
        "call\tcaller\tload\nimpl\towner\tgeneric\t{name}:0\t2\npath\towner\t{name}:5\t{name}:6\ninstances-complete\nbody caller\nload(Acquire)\n"
    );
    let new = old.replace("generic", "concrete").replace(":5\t", ":7\t").replace(":6\n", ":26\n");
    let expected = BTreeMap::from([((file, 0), std::iter::once(7..26).collect())]);
    let before = parse(src, &old)?;
    before.compare(&parse(src, &new)?, &expected)?;
    for bad in [
        new.replace("\tload\n", "\tother\n"),
        new.replace("Acquire", "Relaxed"),
        new.replace(":26\n", ":27\n"),
        new.replace("\t2\n", "\t1\n"),
        new.replace("concrete", "generic"),
    ] {
        assert!(before.compare(&parse(src, &bad)?, &expected).is_err(), "{bad}");
    }
    Ok(())
}
