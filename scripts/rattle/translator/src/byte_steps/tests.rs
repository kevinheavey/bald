use super::*;
use crate::{emit, graph::Graph};

const ORIGINAL: &str = r#"
use std::ffi::c_void;
pub fn add(pointer:*mut c_void,count:usize)->*mut c_void {
    pointer.wrapping_byte_add(count)
}
pub fn subtract(pointer:*const u32,count:usize)->*const u32 {
    pointer.wrapping_byte_sub(count)
}
pub fn signed(pointer:*mut u32,count:isize)->*mut u32 {
    pointer.wrapping_byte_offset(count)
}
pub fn both(pointer:*mut u32,count:usize)->*mut u32 {
    let next:*mut u32=pointer.wrapping_byte_add(count);
    next.wrapping_byte_sub(count)
}
#[cfg(test)]
fn in_test(pointer:*mut c_void) {
    assert_eq!((pointer.wrapping_byte_add(3),42),(add(pointer,3),42));
}
"#;

const REGION: &str = r#"
use std::marker::PhantomData;
#[derive(Clone, Copy)]
pub struct Span<'a> {
    start: *mut std::ffi::c_void,
    bytes: usize,
    live: PhantomData<&'a ()>,
}
impl<'a> Span<'a> {
    #[inline]
    fn tail(self, n: usize) -> Self {
        Self { start: self.start.wrapping_byte_add(n), bytes: self.bytes - n, ..self }
    }
    pub fn checked(self, n: usize) -> Option<Self> {
        (n <= self.bytes).then(|| self.tail(n))
    }
}
"#;

#[test]
fn keeps_the_user_type_of_a_struct_update_and_its_inlined_copies() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let graph = fixture(temp.path(), REGION)?;
    let resolver = Resolver::new(&graph)?;
    let (_, changes) = emit::generate(temp.path(), "offsets", &graph["offsets"], &BTreeMap::new(), &resolver)?;
    let edit = changes.iter().find(|e| e["rule"] == "wrapping byte pointer steps").context("missing byte step")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 1);
    assert_eq!(edit["comparisons"].as_array().unwrap().len(), 2);
    Ok(())
}

fn fixture(root: &Path, source: &str) -> Result<Graph> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Graph::from([("offsets".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

#[test]
fn signed_unsigned_readonly_and_test_only_calls() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = fixture(root, ORIGINAL)?;
    let r = Resolver::new(&g)?;
    let (label, changes) = emit::generate(root, "offsets", &g["offsets"], &BTreeMap::new(), &r)?;
    let report = changes.iter().find(|e| e["rule"] == "wrapping byte pointer steps").context("no pointer report")?;
    let calls = report["sites"].as_array().context("missing calls")?;
    assert_eq!(calls.len(), 6);
    assert!(calls.iter().all(|c| c["test"] == true));
    assert_eq!(calls.iter().filter(|c| c["library"] == false).count(), 1);
    assert_eq!(report["comparisons"].as_array().unwrap().len(), 2);
    let out = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(out.contains("(pointer as *mut u8).wrapping_add(count).cast()"));
    assert!(out.contains("(pointer as *const u8).wrapping_sub(count).cast()"));
    assert!(out.contains("(pointer as *mut u8).wrapping_offset(count).cast()"));
    assert_eq!(fs::read_to_string(root.join("src/lib.rs"))?, ORIGINAL);
    Ok(())
}

#[test]
fn avoids_unrelated_method_and_refuses_wide_pointers_and_duplicate_expansions() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let g = fixture(tmp.path(), "")?;
    let p = &g["offsets"];
    let r = Resolver::new(&g)?;
    let src = &p.src;
    for (code, reason) in [
        ("struct A; impl A {fn wrapping_byte_add(self,_:usize)->Self {self}} fn f(x:A)->A{x.wrapping_byte_add(3)}", ""),
        ("fn f(p:*const [u8])->*const [u8] {p.wrapping_byte_add(3)}", "direct, sized"),
        ("fn f<T:?Sized>(p:*mut T)->*mut T {p.wrapping_byte_sub(0)}", "direct, sized"),
        (
            "macro_rules! twice {($e:expr)=>{($e,$e)}} fn f(p:*const u32){let _=twice!(p.wrapping_byte_add(2));}",
            "more than once",
        ),
        (
            "macro_rules! step {($p:expr)=>{$p.wrapping_byte_add(4)}} fn f(p:*const u32)->*const u32{step!(p)}",
            "direct, sized",
        ),
        (
            r#"#[cfg(not(test))]type P=*mut u32;
          #[cfg(test)]struct P;
          #[cfg(test)]impl P {fn wrapping_byte_add(self,_:usize)->Self {self}}
          fn step(p:P)->P{p.wrapping_byte_add(0)}"#,
            "non-pointer code",
        ),
    ] {
        fs::write(src.join("lib.rs"), code)?;
        let facts = r.discover("offsets", p, src)?;
        if reason.is_empty() {
            assert!(!candidate(&facts));
        } else {
            assert!(candidate(&facts), "{code}");
            let failed = apply(src, "offsets", p, &r, &facts).unwrap_err();
            ensure!(format!("{failed:#}").contains(reason), "{code}: {failed:#}");
        }
        assert_eq!(fs::read_to_string(src.join("lib.rs"))?, code);
    }
    Ok(())
}

#[test]
fn changed_stride_does_not_pass_operation_check() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let source = "pub fn plus(p:*const u32,n:usize)->*const u32{p.wrapping_byte_add(n)}";
    let g = fixture(tmp.path(), source)?;
    let p = &g["offsets"];
    let r = Resolver::new(&g)?;
    let lookup = || r.executable_fingerprints("offsets", p, &p.src, false, false, BodyRule::ByteSteps);
    let original = lookup()?;
    fs::write(p.src.join("lib.rs"), source.replace("wrapping_byte_add", "wrapping_add"))?;
    let changed = lookup()?;
    assert!(crate::projection::comparison(&original, &changed, &original, &changed).is_err());
    Ok(())
}

const CLIENT: &str = r#"fn main() {
    let mut values=[8u32;16];
    let p=values.as_mut_ptr();
    let start=p.addr();
    for step in [0usize,1,3,4,7,16,63,usize::MAX] {
        assert_eq!(offsets::add(p.cast(),step).addr(),start.wrapping_add(step));
        assert_eq!(offsets::subtract(p,step).addr(),start.wrapping_sub(step));
        assert_eq!(offsets::both(p,step).addr(),start);
    }
    for delta in [isize::MIN,-128,-1,0,1,3,8,isize::MAX] {
        assert_eq!(offsets::signed(p,delta).addr(),start.wrapping_add(delta as usize));
    }
    let cell=offsets::signed(p,4);
    unsafe { *cell=45; }
    assert_eq!(values[1],45);
    assert_eq!(values[4],8);
}"#;

#[test]
#[ignore = "links a raw-pointer client with the stock Rattle library"]
fn wrapping_boundaries_and_one_in_bounds_write() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let temp = tempfile::tempdir()?;
    let g = fixture(temp.path(), ORIGINAL)?;
    let p = &g["offsets"];
    let r = Resolver::new(&g)?;
    let (label, _) = emit::generate(&root, "offsets", p, &BTreeMap::new(), &r)?;
    crate::compare::fixture::rust_client(temp.path(), &p.src.join("lib.rs"), "offsets", CLIENT, b"")?;
    crate::compare::fixture::linked_client(&root, &label, CLIENT, b"", "cc_deps=[],", |_| Ok(()))
}
