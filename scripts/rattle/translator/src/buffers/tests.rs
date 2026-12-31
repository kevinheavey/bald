use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const INPUT: &str = r#"
#![forbid(unsafe_code)]
#![deny(unused_imports)]
use core::cell::Cell as Slot;

pub fn array<T, const N: usize>(v: Box<[T]>) -> Result<Box<[T; N]>, Box<[T]>> {
    v.try_into()
}
pub fn special(out: &mut [u8]) {
    let all = Slot::from_mut(out).as_slice_of_cells();
    for i in 1..4 { all[i].set(all[i - 1].get() + 1); }
}
pub fn execute() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    struct Owned;
    impl Drop for Owned {
        fn drop(&mut self) { COUNT.fetch_add(1, Ordering::SeqCst); }
    }
    let e = array::<u16,0>(Vec::new().into_boxed_slice()).unwrap();
    assert_eq!(e.len(), 0);
    let z = array::<Owned,3>(vec![Owned,Owned,Owned].into_boxed_slice()).ok().unwrap();
    assert_eq!(COUNT.load(Ordering::SeqCst),0);
    drop(z);
    assert_eq!(COUNT.load(Ordering::SeqCst),3);
    let v = vec![Box::new(Owned),Box::new(Owned)].into_boxed_slice();
    let p = v.as_ptr();
    let err = array::<_,1>(v).err().unwrap();
    assert_eq!(err.as_ptr(), p);
    assert_eq!(err.len(), 2);
    let ok = array::<_,2>(err).ok().unwrap();
    assert_eq!(ok.as_ptr(), p);
    assert_eq!(COUNT.load(Ordering::SeqCst),3);
    drop(ok);
    assert_eq!(COUNT.load(Ordering::SeqCst),5);
    let mut bytes = [90,11,1,2,3,7];
    special(&mut bytes[1..5]);
    assert_eq!(bytes, [90,11,12,13,14,7]);
}
"#;

#[test]
fn transfer_retains_pointer_error_drop_and_overlapping_view() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), INPUT)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let (label, edits) = emit::generate(root, "transfers", &p, &BTreeMap::new(), &r)?;
    let edit = edits.iter().find(|e| e["rule"] == "slice conversions").context("missing slice edits")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 2);
    assert_eq!(edit["removed_imports"].as_array().unwrap().len(), 1);
    let package = root.join(label.trim_start_matches("//"));
    let text = fs::read_to_string(package.join("src/lib.rs"))?;
    for needle in ["#![forbid(unsafe_code)]", "fn special", "fn execute"] {
        assert!(text.contains(needle));
        assert_eq!(INPUT.find(needle), text.find(needle));
    }
    assert!(text.contains("v.__rt_arr()") && text.contains("::rt_buf::view(out)") && text.ends_with(TRAIT));
    let libs = crate::support::libraries(root, &package)?;
    assert_eq!(libs.len(), 1);
    assert_eq!(edit["support"]["library"], libs[0].label);
    let support = root.join(libs[0].label.trim_start_matches("//")).join("src/lib.rs");
    let lib = root.join("librt_buf.rlib");
    assert_eq!(fs::read_to_string(&support)?, SOURCE);
    assert!(
        Command::new("rustc")
            .args(["--edition=2024", "-O", "--crate-name", NAME, "--crate-type=lib"])
            .arg(&support)
            .arg("-o")
            .arg(&lib)
            .status()?
            .success()
    );
    let fixture = root.join("control.rs");
    let exe = root.join("control");
    for code in [INPUT, &text] {
        fs::write(&fixture, format!("{code}\nfn main() {{ execute() }}\n"))?;
        assert!(
            Command::new("rustc")
                .args(["--edition=2024", "-O", "--extern"])
                .arg(format!("{NAME}={}", lib.display()))
                .arg(&fixture)
                .arg("-o")
                .arg(&exe)
                .status()?
                .success()
        );
        assert!(Command::new(&exe).status()?.success());
    }
    fs::write(&support, SOURCE.to_owned() + "\n")?;
    assert!(crate::support::libraries(root, &package).is_err());
    Ok(())
}

#[test]
fn ignores_unrelated_calls_and_rejects_ambiguous_edits() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let src = root.join("src");
    fs::create_dir(&src)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let generate = |code: &str| -> Result<_> {
        fs::write(p.src.join("lib.rs"), code)?;
        emit::generate(root, "aliases", &p, &BTreeMap::new(), &r)
    };
    let untouched = r#"
        struct Other;
        impl Other {
            fn try_into(self) -> Result<Box<[u8; 3]>,Box<[u8]>> { Ok(Box::new([0;3])) }
        }
        struct Cell;
        impl Cell {
            fn from_mut(_: &mut [u8]) -> Self { Cell }
            fn as_slice_of_cells(self) -> &'static [core::cell::Cell<u8>] { &[] }
        }
        pub fn f(s:&mut [u8], v:Vec<u8>) {
            let _ = Other.try_into();
            let _:Result<[u8; 3],_> = v.try_into();
            let _ = Cell::from_mut(s).as_slice_of_cells();
        }
    "#;
    let (label, edits) = generate(untouched)?;
    assert!(!edits.iter().any(|e| e["rule"] == "slice conversions"));
    let pkg = root.join(label.trim_start_matches("//"));
    assert_eq!(fs::read_to_string(pkg.join("src/lib.rs"))?, untouched);
    assert!(crate::support::libraries(root, &pkg)?.is_empty());
    let conditional = "#[cfg(not(test))] pub fn f(v:Box<[u8]>)->Result<Box<[u8;4]>,Box<[u8]>> {v.try_into()}";
    let annotated = INPUT.replace("from_mut(out)", "from_mut(/* preserve me */out)");
    let indirect = INPUT.replace("v.try_into()", "macro_rules! id { ($x:expr) => { $x } } id!(v.try_into())");
    for (code, message) in [
        (format!("{INPUT}\npub fn __rt_arr() {{}}"), "collision"),
        (format!("{INPUT}\nmod rt_buf {{}}"), "collision"),
        (conditional.to_string(), "cfg(test)"),
        (annotated, "coordinates"),
        (indirect, "indirect boxed conversion"),
    ] {
        let err = format!("{:#}", generate(&code).unwrap_err());
        assert!(err.contains(message), "{err}");
    }
    Ok(())
}

const FIXTURE: &str = include_str!("../../fixtures/buffers/lib.rs");

#[test]
#[ignore = "used by audit/box_slice.py with a staged Rattle workspace"]
fn stage_buffers() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), FIXTURE)?;
    let p = Package {
        src,
        edition: "2024".into(),
        profile: json!({"debug_assertions":false,"overflow_checks":false}),
        ..Default::default()
    };
    let graph = Graph::from([("buffers".into(), p)]);
    let (root, toolchain) = crate::staging::workspace()?;
    let r = Resolver::new(&graph)?;
    let (label, changes) = emit::generate(&root, "buffers", &graph["buffers"], &BTreeMap::new(), &r)?;
    assert_eq!(changes.iter().filter(|e| e["rule"] == "slice conversions").count(), 1);
    crate::probe::run(
        &root,
        &toolchain,
        &graph,
        &["buffers".into()],
        &BTreeMap::from([("buffers".into(), label.clone())]),
        dir.path(),
    )?;
    println!("buffers evidence {} {label}", digest_bytes(FIXTURE.as_bytes()));
    Ok(())
}
