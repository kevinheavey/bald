use super::*;
use crate::{emit, graph::Graph};

const COMPLETE: &str = r#"
use std::alloc::{System as Host, Layout};
pub use core::alloc::{GlobalAlloc as Manager,LayoutError};
pub struct Outer;
unsafe impl Manager for Outer {
    unsafe fn alloc(&self,l:Layout)->*mut u8 {unsafe{Host.alloc(l)}}
    unsafe fn alloc_zeroed(&self,l:Layout)->*mut u8 {unsafe{Host.alloc_zeroed(l)}}
    unsafe fn dealloc(&self,p:*mut u8,l:Layout){unsafe{Host.dealloc(p,l)}}
    unsafe fn realloc(&self,p:*mut u8,l:Layout,n:usize)->*mut u8 {unsafe{Host.realloc(p,l,n)}}
}
"#;

fn package(dir: &Path, source: &str) -> Result<Graph> {
    let src = dir.join("source/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), source)?;
    Ok(Graph::from([("store".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

#[test]
fn checked_implementation_and_deterministic_foreign_archive() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let g = package(root, COMPLETE)?;
    let r = Resolver::new(&g)?;
    let (label, edits) = emit::generate(root, "store", &g["store"], &BTreeMap::new(), &r)?;
    let unit = root.join(label.trim_start_matches("//"));
    let lib = crate::support::libraries(root, &unit)?;
    assert_eq!(lib.len(), 1);
    assert_eq!(lib[0].name, NAME);
    let implementation = root.join(lib[0].label.trim_start_matches("//"));
    let edit = edits.iter().find(|e| e["rule"] == "system allocator bindings").context("absent System evidence")?;
    assert_eq!(edit["classification"], "foreign");
    assert_eq!(edit["imports"].as_array().unwrap().len(), 2);
    assert_eq!(edit["explicit_implementations"].as_array().unwrap().len(), 1);
    assert_eq!(edit["archive"]["definitions"].as_object().unwrap().len(), 4);
    let version = std::process::Command::new("rustc").arg("-Vv").output()?;
    assert!(version.status.success());
    assert_eq!(edit["archive"]["rustc"], String::from_utf8(version.stdout)?.trim());
    assert_eq!(
        edit["archive"]["undefined"],
        json!(["calloc", "free", "malloc", "memcpy", "memset", "posix_memalign", "realloc"])
    );
    let staged = fs::read_to_string(unit.join("src/lib.rs"))?;
    assert_eq!(staged, COMPLETE.replace("std::alloc", "rt_system ").replace("core::alloc", "rt_system  "));
    // A second fresh native build must have exactly the same content, even
    // across different temporary paths. The archive is part of the identity.
    let (second, metadata) = native::publish(root)?;
    assert_eq!(second, lib[0].label);
    assert_eq!(metadata, edit["archive"]);
    fs::write(implementation.join("native.a"), "corrupt")?;
    assert!(crate::support::libraries(root, &unit).is_err());
    Ok(())
}

#[test]
fn reject_incomplete_or_ambiguous_bindings() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let g = package(root, "")?;
    let r = Resolver::new(&g)?;
    let generate = |s: &str| -> Result<_> {
        fs::write(g["store"].src.join("lib.rs"), s)?;
        emit::generate(root, "store", &g["store"], &BTreeMap::new(), &r)
    };
    let shadow = "mod local {pub struct System;pub trait GlobalAlloc{}} pub use local::{System,GlobalAlloc};";
    let (_, edits) = generate(shadow)?;
    assert!(edits.iter().all(|e| e["rule"] != "system allocator bindings"));
    let incomplete = COMPLETE.lines().filter(|s| !s.contains("fn alloc_zeroed(")).collect::<Vec<_>>().join("\n");
    for (source, reason) in [
        (incomplete.as_str(), "implicit GlobalAlloc defaults"),
        ("use std::alloc::{System,alloc};", "unsupported mixed allocator binding"),
        ("use std::alloc::System;#[global_allocator] static HOST:System=System;", "global allocator installation"),
        ("use std::alloc::System;#[cfg(test)] use core::alloc::GlobalAlloc;", "allocator bindings differ"),
        ("use std::alloc::System;mod rt_system {}", "helper name collision"),
    ] {
        let err = generate(source).unwrap_err();
        ensure!(format!("{err:#}").contains(reason), "{source}: {err:#}");
    }
    Ok(())
}

#[test]
fn reject_partial_evidence() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(root.join("lib.rs"), "use std::alloc::System;\n")?;
    let row = format!("system_import\t{}:0\tSystem", root.join("lib.rs").display());
    assert!(select(root, &row).is_err());
    assert!(select(root, &format!("{row}\nsystem_complete\n{row}")).is_err());
    Ok(())
}
