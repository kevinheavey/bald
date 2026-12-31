use super::*;
use crate::{emit, graph::Graph};

const INPUT: &str = r#"
mod queries {
    use std::alloc::Layout;
    use std::mem as bytes;
    #[derive(Clone,Copy)]
    struct Info { len: usize, alignment: usize }
    const GROUP:usize = 16;
    impl Info {
        const fn of<T>() -> Self {
            let shape = Layout::new::<T>();
            Self {len: shape.size(), alignment: if shape.align() > GROUP { shape.align() } else { GROUP }}
        }
    }
    trait Facts: Sized {
        const EMPTY:bool = bytes::size_of::<Self>() == 0;
        const DROPS:bool = bytes::needs_drop::<Self>();
    }
    impl<T> Facts for T {}
    struct Store<T>(T);
    impl<T> Store<T> {
        pub(crate) const INITIAL:usize = if bytes::size_of::<T>() == 1 {
            8
        } else if bytes::size_of::<T>() <= 1024 {
            4
        } else {
            1
        };
        const INFO:Info = Info::of::<T>();
        fn values()->(usize,usize,usize,bool) {
            let i=Self::INFO;
            (i.len,i.alignment,Self::INITIAL,T::EMPTY)
        }
    }
    pub fn info<T>()->(usize,usize,usize,bool) { Store::<T>::values() }
    pub fn release<T>(item:T) { if T::DROPS { core::mem::drop(item); } }
}
pub use queries::{info,release};
"#;

fn input(root: &Path) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), INPUT)?;
    Ok(Package { src, edition: "2021".into(), ..Default::default() })
}

#[test]
fn resolution_and_formula_are_preserved() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(tmp.path(), "sizing", &p, &BTreeMap::new(), &r)?;
    let change = changes.iter().find(|e| e["rule"] == "generic layout queries").context("no generic layout queries")?;
    assert_eq!(change["sites"].as_array().unwrap().len(), 4);
    assert_eq!(change["sites"].as_array().unwrap().iter().filter(|s| s["drop_guard"] == true).count(), 1);
    assert!(change["limit"].as_str().unwrap().contains("needs_drop"));
    for mode in ["library", "test"] {
        assert_eq!(change["resolution_sha256"][mode].as_str().unwrap().len(), 64);
    }
    let source = fs::read_to_string(tmp.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(source.contains("pub(crate) const fn __rt_layout_query_initial()"));
    assert!(source.contains("if bytes::size_of::<T>() <= 1024"));
    assert!(source.contains("Self::__rt_layout_query_info()"));
    assert!(source.contains("<T as crate::queries::Facts>::__rt_layout_query_empty()"));
    assert!(source.contains("<T as crate::queries::Facts>::__rt_layout_query_drops()"));
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, INPUT);
    Ok(())
}

#[test]
fn refuse_partial_or_observable_formulas() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let base = "struct S<T>(T);impl<T>S<T>{const X:usize=core::mem::size_of::<T>();fn f()->usize{Self::X}}";
    for code in [
        base.replace("=core", "=1/core"),
        base.replace("=core","=1+core"),
        base.replace("=core","=panic_if::<T>() + core")+
            " const fn panic_if<T>()->usize{if core::mem::size_of::<T>()==1 {panic!()} 0}",
        base.replace("core::mem::size_of", "fallible")+
            " const fn fallible<T>()->usize{1/core::mem::size_of::<T>()}",
        base.replace("core::mem::size_of", "custom::size_of")+
            " mod custom{pub const fn size_of<T>()->usize{99}}",
        base.replace("struct S", "pub struct S").replace("const X","pub const X"),
        format!("{base} fn match_it(x:usize)->bool{{matches!(x,S::<u8>::X)}}"),
        "trait Q:Sized{const X:usize=core::mem::align_of::<Self>();} impl Q for i32{const X:usize=2;} impl Q for u8{} fn val<T:Q>()->usize{T::X}".into(),
        "trait Q:Sized{const X:usize=core::mem::align_of::<Self>();} impl<T> Q for T{} const fn val<T:Q>()->usize{T::X}".into(),
    ] {
        fs::write(p.src.join("lib.rs"),&code)?;
        let before=r.discover("sizing",&p,&p.src)?;
        ensure!(read(&p.src,&before,false)?.sites.is_empty(),"unexpected layout change for {code}");
    }
    let changed = base.replace("Self::X", "#[cfg(test)] {let _=Self::X;} Self::X");
    fs::write(p.src.join("lib.rs"), &changed)?;
    let rows = r.discover("sizing", &p, &p.src)?;
    let err = apply(&p.src, "sizing", &p, &r, &rows).unwrap_err();
    ensure!(format!("{err:#}").contains("differ under cfg(test)"), "{err:#}");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, changed);
    Ok(())
}

#[test]
fn reject_observable_or_misleading_drop_queries() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for code in [
        INPUT.replace("pub fn release<T>(item:T)", "pub fn value<T>()->bool { T::DROPS } pub fn release<T>(item:T)"),
        INPUT.replace("core::mem::drop(item);", "let _ = item;"),
        INPUT.replace("core::mem::drop(item);", "println!(\"visible\");core::mem::drop(item);"),
        INPUT.replace("core::mem::drop(item);", "crate::custom::drop(item);") + " mod custom {pub fn drop<T>(_:T){}}",
        INPUT.replace("core::mem::drop(item);", "core::mem::drop(17usize);"),
        INPUT.replace("if T::DROPS", "if T::DROPS && { println!(\"visible\"); true }"),
        INPUT.replace("bytes::needs_drop::<Self>()", "bytes::needs_drop::<Self>() == false"),
        INPUT.replace(
            "if T::DROPS { core::mem::drop(item); }",
            "if T::DROPS { core::mem::drop(item); } else { println!(\"else\"); }",
        ),
    ] {
        fs::write(p.src.join("lib.rs"), &code)?;
        let before = r.discover("sizing", &p, &p.src)?;
        let err = apply(&p.src, "sizing", &p, &r, &before).unwrap_err();
        ensure!(format!("{err:#}").contains("observable needs_drop value"), "{err:#}");
        assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, code);
    }
    Ok(())
}

#[test]
fn cleanup_loops_and_erased_callbacks() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let additions = r#"
    struct Slot<X>(*mut X);
    impl<X> Slot<X>{
        unsafe fn dispose(&self) { self.0.drop_in_place(); }
    }
    struct List{count:usize}
    impl List {
        unsafe fn clear<T>(&self, elements:&[Slot<T>]) {
            if T::DROPS && self.count != 0 {
                for value in elements { value.dispose(); }
            }
        }
    }
    unsafe fn callback<T>() -> Option<unsafe fn(*mut u8)>{
        if T::DROPS {
            Some(|p| core::ptr::drop_in_place(p as *mut T))
        } else {
            None
        }
    }
"#;
    let code = INPUT.replace("    pub fn release", &format!("{additions}    pub fn release"));
    fs::write(p.src.join("lib.rs"), &code)?;
    let rows = r.discover("sizing", &p, &p.src)?;
    let change = apply(&p.src, "sizing", &p, &r, &rows)?.context("no cleanup guards")?;
    let s = change["sites"].as_array().unwrap().iter().find(|s| s["drop_guard"] == true).unwrap();
    assert_eq!(s["reads"].as_array().unwrap().len(), 3);
    for bad in
        [code.replace("as *mut T", "as *mut usize"), code.replace("elements:&[Slot<T>]", "elements:&[Slot<u32>]")]
    {
        fs::write(p.src.join("lib.rs"), &bad)?;
        let rows = r.discover("sizing", &p, &p.src)?;
        ensure!(
            format!("{:#}", apply(&p.src, "sizing", &p, &r, &rows).unwrap_err())
                .contains("observable needs_drop value")
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn strict_generic_layouts() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = input(tmp.path())?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = emit::generate(&root, "sizing", &p, &BTreeMap::new(), &r)?;
    let client = tmp.path().join("client.rs");
    fs::write(
        &client,
        r#"
struct Dispose;
impl Drop for Dispose {fn drop(&mut self) {}}
#[repr(align(64))]
struct Wide(u8);
struct Plain(u8);
struct Count<'a>(&'a mut usize);
impl Drop for Count<'_> {
    fn drop(&mut self){ *self.0+=1; }
}
fn check<T>(){
    let (size, alignment, start, zero) = sizing::info::<T>();
    assert_eq!(size,core::mem::size_of::<T>());
    assert_eq!(alignment,core::mem::align_of::<T>().max(16));
    assert_eq!(start,if size==1{8}else if size<=1024{4}else{1});
    assert_eq!(zero,size==0);
    println!("{size} {alignment} {start} {zero}");
}
fn main(){
    check::<()>(); check::<u8>(); check::<u64>(); check::<Dispose>(); check::<Wide>();
    check::<[u8;1024]>(); check::<[u8;1025]>(); check::<Vec<u16>>();
    let mut count=0usize;
    sizing::release(Count(&mut count));
    sizing::release(Some(Count(&mut count)));
    sizing::release(None::<Count>);
    sizing::release([Plain(1),Plain(2)]);
    sizing::release(Wide(1));
    sizing::release(Dispose);
    sizing::release::<[Dispose;0]>([]);
    assert_eq!(count,2);
    println!("dropped {count}");
}
"#,
    )?;
    crate::compare::run_units(&root, &[("sizing".into(), &p, &label)], &client, Default::default(), tmp.path(), &r)
}
