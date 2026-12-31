use super::*;
use crate::{emit, graph::Graph};

const DIRECT: &str = r#"
use core::sync::atomic::{AtomicPtr,Ordering};
type Address = *mut ();
type Action = unsafe fn(u8) -> u8;
unsafe fn detect(x:u8) -> u8 {let fun=target as Action; GLOBAL.store(fun as Address,Ordering::Relaxed);unsafe{fun(x)}}
unsafe fn target(x:u8) -> u8 {x.wrapping_add(1)}
static GLOBAL:AtomicPtr<()> =AtomicPtr::new(detect as Address);
pub fn dispatch(x:u8)->u8{unsafe{core::mem::transmute::<Address, Action>(GLOBAL.load(Ordering::Relaxed))(x)}}"#;

const MACRO: &str = r#"
macro_rules! publish {
    ($t:ty, $name:ident) => {
        pub fn $name(n:$t)->$t{
            type Data = *mut ();
            type Call = fn($t)->$t;
            fn route(n:$t)->$t{n.wrapping_add(8)}
            static ROUTE:core::sync::atomic::AtomicPtr<()> = core::sync::atomic::AtomicPtr::new(route as Data);
            let f=ROUTE.load(core::sync::atomic::Ordering::Relaxed);
            unsafe { core::mem::transmute::<Data,Call>(f)(n) }
        }
    };
}
publish!(u8,byte);
publish!(u32,word);
"#;

fn fixture(root: &Path, source: &str) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    })
}

#[test]
fn static_initializer_and_atomic_update_are_rechecked() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for (text, sites) in [(DIRECT, 2), (MACRO, 1)] {
        let p = fixture(root, text)?;
        let (label, edits) = emit::generate(root, "route", &p, &BTreeMap::new(), &r)?;
        let edit = edits.iter().find(|e| e["rule"] == "opaque function storage").context("missing conversions")?;
        assert_eq!(edit["sites"].as_array().unwrap().len(), sites);
        assert_eq!(edit["conversions"], 2);
        let code = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
        assert_eq!(code.matches("unsafe { ::core::mem::transmute").count(), sites);
        assert_eq!(code.matches("Ordering::Relaxed").count(), text.matches("Ordering::Relaxed").count());
    }
    Ok(())
}

#[test]
fn ambiguous_types_and_public_macros_are_rejected() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for (source, expected) in [
        (DIRECT.replace("type Action =", "type Extra = unsafe fn(u8)->u8; type Action ="), "ambiguous"),
        (DIRECT.replace("detect as Address", "detect as *mut ()"), "named alias"),
        (MACRO.replace("macro_rules!", "#[macro_export] macro_rules!"), "exported"),
        (MACRO.replace("publish!(u32", "#[cfg(test)] publish!(u32"), "cfg(test)"),
        (DIRECT.replace("unsafe fn", "unsafe extern \"C-unwind\" fn"), "direct Rust"),
    ] {
        let p = fixture(root, &source)?;
        let facts = r.discover("route", &p, &p.src)?;
        let error = apply(&p.src, "route", &p, &r, &facts).unwrap_err();
        assert!(format!("{error:#}").contains(expected), "{expected}: {error:#}");
    }
    Ok(())
}

#[test]
fn compare_canonical_ffi_types_and_reject_real_signature_drift() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let sample = r#"
#[cfg(test)]
pub use core::ffi::c_void as Element;
#[cfg(not(test))]
pub use std::ffi::c_void as Element;
type Callback = unsafe extern "C" fn(*mut Element);
type Address = *mut ();
unsafe extern "C" fn init(_: *mut Element) {}
pub fn initial() -> Address { init as Address }
"#;
    let p = fixture(tmp.path(), sample)?;
    let (before, edits) = emit::generate(tmp.path(), "route", &p, &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|e| e["rule"] == "opaque function storage").context("no cast")?;
    assert_eq!(edit["sites"][0]["resolved"]["owners"]["initial"], "unsafe extern \"C\" fn(*mut core::ffi::c_void)");
    assert!(tmp.path().join(before.trim_start_matches("//")).is_dir());
    let p = fixture(tmp.path(), &sample.replace("core::ffi::c_void", "core::primitive::u8"))?;
    let facts = r.discover("route", &p, &p.src)?;
    let error = apply(&p.src, "route", &p, &r, &facts).unwrap_err();
    assert!(format!("{error:#}").contains("function pointer conversions differ under cfg(test)"), "{error:#}");
    Ok(())
}

#[test]
fn retain_c_abi_and_private_tag_in_atomic_slot() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let sample = r#"
pub mod cache {
    use core::sync::atomic::{AtomicPtr,Ordering};
    struct Slot;
    type Callback=unsafe extern "C" fn(*mut u32) -> u32;
    static PICK:AtomicPtr<Slot>=AtomicPtr::new(core::ptr::null_mut());
    unsafe extern "C" fn current(value:*mut u32)->u32 { unsafe{*value} }
    pub fn ensure_selected() {
        PICK.compare_exchange(core::ptr::null_mut(),current as *mut Slot,Ordering::Relaxed,Ordering::Relaxed).ok();
    }
    pub fn invoke(value:&mut u32)->u32 {
        let run:Callback=unsafe{core::mem::transmute(PICK.load(Ordering::Relaxed))};
        unsafe{run(value)}
    }
}
"#;
    for source in [sample.to_owned(), DIRECT.replace("unsafe fn", "unsafe extern \"C\" fn")] {
        let p = fixture(root, &source)?;
        let (label, edits) = emit::generate(root, "route", &p, &BTreeMap::new(), &r)?;
        let change = edits.iter().find(|e| e["rule"] == "opaque function storage").context("missing C conversion")?;
        let code = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
        if source == sample {
            assert_eq!(change["sites"][0]["resolved"]["target"], "*mut cache::Slot");
            assert!(code.contains("transmute::<Callback, *mut Slot>(current as Callback)"));
        } else {
            assert_eq!(change["conversions"], 2);
        }
    }
    for unsuitable in ["pub struct Slot;", "struct Slot(u32);"] {
        let p = fixture(root, &sample.replace("struct Slot;", unsuitable))?;
        assert!(!candidate(&r.discover("route", &p, &p.src)?));
    }
    Ok(())
}

#[test]
fn only_label_bijections_and_matching_instructions_are_tolerated() -> Result<()> {
    let before = "fn route() {\n    _1 = move _2 as *mut () (FnPtrToPtr);\n    _4 = const {alloc16: &u8};\n}\n\
        alloc16 (static: TABLE, size: 16, align: 8) {\n    0x00 │ ╾───alloc17<imm>────╼ 07 00 00 00 00 00 00 00 │ ╾──────╼........\n}\n\
        alloc17 (fn: detect)\nalloc18 (size: 8, align: 8) {\n    ╾───────alloc17───────╼                         │ ╾──────╼\n}\n";
    let after = before.replace("FnPtrToPtr", "Transmute").replace("alloc16", "alloc25").replace("alloc17", "alloc26");
    let compare = |changed: &str| mir::compare(before, changed, BTreeMap::from([(("route", "*mut ()"), 1)]));
    assert_eq!(compare(&after)?, 2);
    for tampered in [
        after.replace("move _2", "move _3"),
        after.replace("07 00", "06 00"),
        after.replace("fn: detect", "fn: other"),
        after.replace("static: TABLE", "static: OTHER"),
        after.replace("alloc25", "alloc26"),
        after.replace("alloc26<imm>", "alloc25<imm>"),
        after.replace("<imm>", "<mut>"),
        after.replace("const {alloc25", "const {alloc16"),
        after.replace("Transmute", "FnPtrToPtr"),
    ] {
        assert!(compare(&tampered).is_err(), "{tampered}");
    }
    assert!(mir::compare("    _1 = const \"alloc16\";", "    _1 = const \"alloc17\";", BTreeMap::new()).is_err());
    for unknown in ["future {alloc16}", "future {alloc26}", "alloc18 (fn: future::alloc17)"] {
        let input = format!("{before}{unknown}\n");
        let output = format!("{after}{unknown}\n");
        let err = mir::compare(&input, &output, BTreeMap::from([(("route", "*mut ()"), 1)])).unwrap_err();
        assert!(err.to_string().contains("unrecognized use"));
    }
    Ok(())
}
