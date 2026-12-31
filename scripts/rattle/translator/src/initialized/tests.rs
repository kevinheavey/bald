use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

const CAST: &str = "&*(part as *const [MaybeUninit<T>] as *const [T])";
const SOURCE: &str = r#"
#![deny(unused_imports)]
use core::mem::MaybeUninit;

pub unsafe fn view<T>(part: &[MaybeUninit<T>]) -> &[T] {
    unsafe { &*(part as *const [MaybeUninit<T>] as *const [T]) }
}

pub fn exercise() {
    let empty: [MaybeUninit<u32>;0] = [];
    assert_eq!(unsafe { view(&empty) }.as_ptr(), empty.as_ptr().cast());
    let zst = [MaybeUninit::new(());17];
    assert_eq!(unsafe { view(&zst) }.len(), 17);
    let mut slots = [MaybeUninit::<u64>::uninit(); 9];
    for (i, slot) in slots[2..8].iter_mut().enumerate() {
        slot.write(i as u64 * 123);
    }
    let initialized = unsafe { view(&slots[2..8]) };
    assert_eq!(initialized.as_ptr(), slots[2..8].as_ptr().cast());
    assert_eq!(initialized, &[0,123,246,369,492,615]);
    let data = [MaybeUninit::new(Box::new(42usize))];
    let result = unsafe { view(&data) };
    assert_eq!(*result[0],42);
    drop(unsafe { data.into_iter().next().unwrap().assume_init() });
}
"#;

#[test]
fn preserves_pointer_extent_and_only_initialized_elements() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let resolver = Resolver::new(&graph)?;
    let generate = |s: &str| -> Result<_> {
        fs::write(src.join("lib.rs"), s)?;
        emit::generate(dir.path(), "written", &p, &BTreeMap::new(), &resolver)
    };
    let (label, edits) = generate(SOURCE)?;
    let edit = edits.iter().find(|e| e["rule"] == "initialized slice view").context("not translated")?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 1);
    assert_eq!(edit["sites"][0]["before"], CAST);
    let text = fs::read_to_string(dir.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert_eq!(text.find("pub fn exercise"), SOURCE.find("pub fn exercise"));
    assert!(text.contains("crate::__iv(part)"));
    let file = dir.path().join("control.rs");
    let exe = dir.path().join("control");
    for code in [SOURCE, &text] {
        fs::write(&file, format!("{code}\nfn main() {{ exercise() }}\n"))?;
        ensure!(
            Command::new("rustc").args(["--edition=2024", "-O"]).arg(&file).arg("-o").arg(&exe).status()?.success(),
            "compile initialized slice"
        );
        ensure!(Command::new(&exe).status()?.success(), "initialized slice behavior");
    }
    let alias = r#"
        #![deny(unused_imports)]
        use core::mem::MaybeUninit as Slot;
        pub unsafe fn convert(part: &[core::mem::MaybeUninit<u8>]) -> &[u8] {
            unsafe { &*(part as *const [Slot<u8>] as *const [u8]) }
        }"#;
    let (_, edits) = generate(alias)?;
    let edit = edits.iter().find(|e| e["rule"] == "initialized slice view").unwrap();
    assert_eq!(edit["removed_imports"].as_array().unwrap().len(), 1);
    let unicode = alias.replace("use core", "use /* μ */ core");
    let error = format!("{:#}", generate(&unicode).unwrap_err());
    assert!(error.contains("non-ASCII import"), "{error}");
    Ok(())
}

#[test]
fn rejects_macro_expansion_cfg_drift_and_unrelated_casts() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    fs::create_dir(&src)?;
    let p = Package { src: src.clone(), edition: "2024".into(), ..Default::default() };
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let generate = |s: &str| -> Result<_> {
        fs::write(src.join("lib.rs"), s)?;
        emit::generate(dir.path(), "plain", &p, &BTreeMap::new(), &r)
    };
    let no = r#"
        #[repr(transparent)] pub struct MaybeUninit<T>(T);
        pub unsafe fn local<T>(part: &[MaybeUninit<T>]) -> &[T] {
            unsafe { &*(part as *const [MaybeUninit<T>] as *const [T]) }
        }
        use core::mem::MaybeUninit as Slot;
        pub unsafe fn change(part: &[Slot<u16>]) -> &[i16] {
            unsafe { &*(part as *const [Slot<u16>] as *const [i16]) }
        }
        pub unsafe fn unique<T>(part: &mut [Slot<T>]) -> &mut [T] {
            unsafe { &mut *(part as *mut [Slot<T>] as *mut [T]) }
        }
        pub unsafe fn raw<T>(part: *const [Slot<T>]) -> *const [T] {
            part as *const [T]
        }
    "#;
    let (_, edits) = generate(no)?;
    assert!(edits.iter().all(|e| e["rule"] != "initialized slice view"));
    let macro_source = r#"
        use core::mem::MaybeUninit;
        macro_rules! capture { ($e:expr) => { ($e, stringify!($e)) } }
        pub unsafe fn both<T>(part: &[MaybeUninit<T>]) -> (&[T], &'static str) {
            unsafe { capture!(&*(part as *const [MaybeUninit<T>] as *const [T])) }
        }
    "#;
    let cfg = SOURCE
        .replace("pub unsafe fn view", "#[cfg(not(test))] pub unsafe fn view")
        .replace("pub fn exercise", "#[cfg(not(test))] pub fn exercise");
    let alias = r#"
        extern crate self as core;
        pub mod mem { pub use std::mem::MaybeUninit; }
        pub mod slice {
            pub unsafe fn from_raw_parts<'a, T>(_: *const T, _: usize) -> &'a [T] { &[] }
        }
        use mem::MaybeUninit;
        pub unsafe fn view<T>(part: &[MaybeUninit<T>]) -> &[T] {
            unsafe { &*(part as *const [MaybeUninit<T>] as *const [T]) }
        }
    "#;
    for (source, reason) in [
        (alias.to_owned(), "unresolved initialized slice helper"),
        (macro_source.to_owned(), "outside macros"),
        (cfg.replace("#![deny(unused_imports)]", ""), "differs under cfg(test)"),
        (format!("{SOURCE}\npub fn __iv(){{}}"), "collision"),
    ] {
        let error = format!("{:#}", generate(&source).unwrap_err());
        assert!(error.contains(reason), "{error}");
    }
    Ok(())
}
