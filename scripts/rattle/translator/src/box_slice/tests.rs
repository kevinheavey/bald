use super::*;
use crate::{
    emit,
    graph::{Graph, Package},
};

const SOURCE: &str = include_str!("../../fixtures/box_slice/lib.rs");

#[test]
#[ignore = "used by audit/box_slice.py with a staged Rattle workspace"]
fn stage_transfer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), SOURCE)?;
    let p = Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    let graph = Graph::from([("payload".into(), p)]);
    let (root, toolchain) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(&root, "payload", &graph["payload"], &BTreeMap::new(), &r)?;
    assert_eq!(changes.iter().filter(|e| e["rule"] == "boxed slice ownership").count(), 1);
    crate::probe::run(
        &root,
        &toolchain,
        &graph,
        &["payload".into()],
        &BTreeMap::from([("payload".into(), label.clone())]),
        dir.path(),
    )?;
    println!("payload evidence {} {label}", digest_bytes(SOURCE.as_bytes()));
    Ok(())
}

#[test]
fn resolved_transfer_preserves_the_allocation() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir_all(&src)?;
    let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let generate = |s: &str| -> Result<_> {
        fs::write(src.join("lib.rs"), s)?;
        emit::generate(dir.path(), "payload", &p, &BTreeMap::new(), &r)
    };
    let (label, changes) = generate(SOURCE)?;
    let edit = changes.iter().find(|e| e["rule"] == "boxed slice ownership").context("no ownership change")?;
    assert_eq!(edit["fixed_width"], true);
    let sites = edit["sites"].as_array().unwrap();
    assert_eq!(sites.len(), 20);
    assert_eq!(sites.iter().filter(|s| s["operation"] == "__ix").count(), 5);
    for op in ["__ib", "_bc", "__rp"] {
        assert_eq!(sites.iter().filter(|s| s["operation"] == op).count(), 1);
    }
    assert!(sites.iter().any(|s| s["operation"] == "__ix" && s["element"] == "T/#0 -> u8"));
    let output = dir.path().join(label.trim_start_matches("//")).join("src/lib.rs");
    let text = fs::read_to_string(&output)?;
    assert!(text.contains("crate::__sp") && text.contains("crate::__ob") && text.contains("crate::__om"));
    assert!(text.contains("crate::__ix") && !text.contains("Box::into_raw"));
    let bin = dir.path().join("client");
    for source in [SOURCE.to_owned(), text] {
        let path = dir.path().join("client.rs");
        fs::write(&path, source + "\nfn main(){exercise()}\n")?;
        ensure!(
            std::process::Command::new("rustc")
                .args(["--edition=2024", "-O"])
                .arg(path)
                .arg("-o")
                .arg(&bin)
                .status()?
                .success(),
            "compiling Rust transfer"
        );
        ensure!(std::process::Command::new(&bin).status()?.success(), "running Rust transfer");
    }
    let extra = SOURCE.replace("Box::from_raw(wide)", "{let _observed=wide; Box::from_raw(wide)}");
    assert!(format!("{:#}", generate(&extra).unwrap_err()).contains("observed outside"));
    for (needle, replacement, reason) in [
        ("let adjusted:", "let _read = original; let adjusted:", "outside"),
        ("let adjusted:", "let _unrelated = (); let adjusted:", "adjacent"),
        ("Box::<[B]>::from_raw(adjusted)", "{let _observe = || adjusted; Box::<[B]>::from_raw(adjusted)}", "outside"),
        ("Box::from_raw(ptr)", "{ let _copy = ptr; Box::from_raw(ptr) }", "outside"),
        ("original as *mut [B]", "original as /* leave */ *mut [B]", "coordinates"),
        (
            "original as *mut [B]",
            "std::ptr::slice_from_raw_parts_mut(original.cast::<B>(), 1)",
            "immediate pointer cast",
        ),
    ] {
        let input = SOURCE.replace(needle, replacement);
        assert_ne!(input, SOURCE);
        let error = format!("{:#}", generate(&input).unwrap_err());
        assert!(error.contains(reason), "{reason}: {error}");
    }
    let extra = SOURCE.replace("Box::from_raw(wide)", "{let check=||wide; let _=check; Box::from_raw(wide)}");
    assert!(format!("{:#}", generate(&extra).unwrap_err()).contains("observed outside"));
    assert!(
        format!("{:#}", generate(&(SOURCE.to_owned() + "\nfn __ob(){}\n")).unwrap_err()).contains("name collision")
    );
    let (_, notes) = generate(
        r#"
        struct Mock;
        impl Mock { fn leak(x:Box<[u32]>)->Box<[u32]>{ x } }
        pub fn retain(x:Box<[u32]>)->Box<[u32]> { Mock::leak(x) }
        pub fn static_ref(x:Box<str>)->&'static mut str { Box::leak(x) }
        pub fn array(x:Box<[usize;1]>)->&'static mut [usize] { Box::leak(x) }
        impl Mock { fn from_raw(_: &mut [u32])->Box<[u32]>{Box::new([0])} }
        impl Mock { fn into_raw(_: Box<[u32]>) -> *mut [u32] { std::ptr::slice_from_raw_parts_mut(std::ptr::null_mut(),0) } }
        fn detached(b:Box<[u32]>) -> *mut u32 { Mock::into_raw(b).cast() }
        fn mimic(x:&mut[u32])->Box<[u32]>{Mock::from_raw(x)}
        unsafe fn other(x:*mut u32)->Box<u32>{unsafe{Box::from_raw(x)}}
        fn sized(b:Box<[u32;1]>) -> *mut u32 { Box::into_raw(b).cast() }
    "#,
    )?;
    assert!(!notes.iter().any(|v| v["rule"] == "boxed slice ownership"));
    Ok(())
}

#[test]
fn outgoing_metadata_cannot_be_observed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir_all(&src)?;
    let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let generate = |s: &str| -> Result<_> {
        fs::write(src.join("lib.rs"), s)?;
        emit::generate(dir.path(), "rawtest", &p, &BTreeMap::new(), &r)
    };
    for (s, why) in [
        ("pub fn len(b:Box<[u8]>)->usize { Box::into_raw(b).len() }", "immediate pointer cast"),
        ("pub fn escape(b:Box<[u8]>)->*mut [u8] { Box::into_raw(b) }", "immediate pointer cast"),
        ("pub fn wide(b:Box<[u8]>)->*mut [i8] { Box::into_raw(b) as *mut [i8] }", "immediate pointer cast"),
        ("pub fn delay(b:Box<[u8]>)->*mut u8 { let p=Box::into_raw(b);p.cast() }", "immediate pointer cast"),
        (
            r#"macro_rules! observe { ($e:expr) => { ($e, stringify!($e)) } }
            pub fn view(b:Box<[u16]>)->(*mut u16,&'static str){observe!(Box::into_raw(b).cast())}"#,
            "outside macros",
        ),
        ("#[cfg(not(test))] pub fn cfg(b:Box<[u8]>)->*mut u8 { Box::into_raw(b).cast() }", "cfg(test)"),
        (
            r#"macro_rules! see { ($e:expr) => { ($e, stringify!($e)) } }
            pub fn view(b:Box<[i8]>)->(&'static mut [i8],&'static str){see!(Box::leak(b))}"#,
            "outside macros",
        ),
        ("pub fn _l() {} pub fn give(b:Box<[u8]>)->&'static mut [u8]{ Box::leak(b) }", "collision"),
        ("#[cfg(not(test))] pub fn give(b:Box<[u8]>)->&'static mut [u8]{ Box::leak(b) }", "cfg(test)"),
        ("pub fn __ix() {} pub fn alias(b:Box<[u8]>)->*mut u8 { Box::into_raw(b).cast() }", "collision"),
    ] {
        let error = format!("{:#}", generate(s).unwrap_err());
        assert!(error.contains(why), "{why}: {error}");
    }
    let (label, edits) = generate(
        r#"
        #![deny(unused_imports)]
        pub fn _l() -> u8 { 1 }
        use std::boxed::Box as Allocation;
        pub fn leave(b:Box<[u8]>)->*mut u32 { Allocation::into_raw(b).cast() }
    "#,
    )?;
    let output = fs::read_to_string(dir.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    ensure!(!output.contains("Allocation") && output.contains("crate::__ix"), "missing transfer");
    let edit = edits.iter().find(|e| e["rule"] == "boxed slice ownership").unwrap();
    assert_eq!(edit["removed_imports"].as_array().unwrap().len(), 1);
    assert!(output.contains("use self::__rt_move_slice::__ix;"));
    let (label, _) = generate(
        r#"
        use std::boxed::Box as Allocation;
        pub fn leave(b:Box<[u8]>)->*mut u32 { Allocation::into_raw(b).cast() }
        #[cfg(test)]
        fn keep(b:Allocation<u32>) -> u32 { *b }
    "#,
    )?;
    let kept = fs::read_to_string(dir.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    ensure!(kept.contains("use std::boxed::Box as Allocation;"), "removed a test import");
    Ok(())
}

#[test]
fn leak_requires_the_global_allocator_and_an_exact_slice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    fs::write(
        src.join("lib.rs"),
        r#"
#![feature(allocator_api)]
use std::alloc::{Allocator, Global as Real, Layout, AllocError};
use std::ptr::NonNull;
pub struct Global;
unsafe impl Allocator for Global {
    fn allocate(&self,l:Layout)->Result<NonNull<[u8]>,AllocError>{Real.allocate(l)}
    unsafe fn deallocate(&self,p:NonNull<u8>,l:Layout){unsafe{Real.deallocate(p,l)}}
}
pub fn pretend(x:Box<[u16],Global>)->&'static mut [u16] {Box::leak(x)}
pub fn generic<A: Allocator+'static>(x:Box<[i64],A>)->&'static mut[i64]{Box::leak(x)}
pub fn fixed(x:Box<[usize;8]>)->&'static mut [usize]{Box::leak(x)}
pub fn sized(x:Box<u8>)->&'static mut u8{Box::leak(x)}
pub fn dynamic(x:Box<str>)->&'static mut str {Box::leak(x)}
pub fn genuine(x:Box<[u32],Real>)->&'static mut [u32]{Box::leak(x)}
pub fn implicit(x:Box<[bool]>)->&'static mut [bool]{Box::leak(x)}
pub fn thread(x:Box<[i8]>)->*mut i8{Box::into_raw(x).cast()}
"#,
    )?;
    let p = Package {
        src: src.clone(),
        edition: "2024".into(),
        // Only this synthetic crate needs the unstable allocator API.
        // Leave the test process and the translator's normal compiler flags alone.
        cargo_env: BTreeMap::from([("RUSTC_BOOTSTRAP".into(), "transfer".into())]),
        ..Default::default()
    };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    for test in [false, true] {
        let facts = r.discover_mode("transfer", &p, &src, test)?;
        let edits = sites(&src, &facts)?;
        let rows =
            edits.values().flat_map(|row| row.values()).map(|(_, op, ty)| (*op, ty.as_str())).collect::<Vec<_>>();
        assert_eq!(rows, [("_l", "u32"), ("_l", "bool"), ("__ix", "i8 -> i8")]);
    }
    Ok(())
}
