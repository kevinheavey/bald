#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
use bald_validate_application::interface::requirements;
use std::fs;
use std::path::Path;
use std::process::Command;

fn build(dir: &Path, file: &str, source: &str, args: &[&str]) -> Vec<u8> {
    fs::write(dir.join("source.c"), source).unwrap();
    let status = Command::new("gcc")
        .current_dir(dir)
        .args(["-O2", "-nostdlib", "-o", file, "source.c"])
        .args(args)
        .status()
        .unwrap();
    assert!(status.success());
    fs::read(dir.join(file)).unwrap()
}

#[test]
fn copy_size_and_tls_class_survive_only_compatible_upgrades() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(dir.join("exports"), "V1 { global: value; data; slot; local: *; };").unwrap();
    let library = |source| {
        build(dir, "libdemo.so", source, &["-fPIC", "-shared", "-Wl,-soname,libdemo.so,--version-script=exports"])
    };
    let old = library("long data; __thread int slot; int value(void) { return 1; }");
    let fixed = build(
        dir,
        "app",
        "extern int value(void); extern long data; extern __thread int slot; long _start(void) { return data+slot+value(); }",
        &["-fno-pie", "-no-pie", "./libdemo.so"],
    );
    let req = requirements(&fixed, &[&old], 0).unwrap();
    assert_eq!(req.required(), 3);
    assert!(req.compare(&old).unwrap().0.is_empty());
    // Deliberate boundary: matching ELF types cannot prove a calling
    // convention. This incompatible C prototype is indistinguishable here.
    let abi = library("long data; __thread int slot; double value(double x) { return x; }");
    assert!(req.compare(&abi).unwrap().0.is_empty());
    let next = library("int data; int slot; int value(void) { return 2; }");
    let (issues, optional) = req.compare(&next).unwrap();
    assert_eq!(optional, 0);
    assert_eq!(issues.len(), 2);
    assert!(issues.iter().all(|i| i.version.as_deref() == Some(b"V1")));
    assert!(issues.iter().any(|i| i.name == b"data" && i.reason == "changed storage size"));
    assert!(issues.iter().any(|i| i.name == b"slot" && i.reason == "changed symbol type"));
}

#[test]
fn unversioned_weak_absence_is_distinct_from_a_required_import() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let library = |source| build(dir, "libdemo.so", source, &["-fPIC", "-shared", "-Wl,-soname,libdemo.so"]);
    let old = library("int optional(void) {return 1;} int value(void){return 2;}");
    let client = build(
        dir,
        "app",
        "extern int value(void); extern int optional(void) __attribute__((weak)); int _start(void){return value()+(optional ? optional() : 0);}",
        &["-fPIE", "-pie", "./libdemo.so"],
    );
    let req = requirements(&client, &[&old], 0).unwrap();
    assert_eq!(req.required(), 1);
    assert!(requirements(&client, &[&old, &old], 0).is_err());
    let next = library("int value(void) {return 2;}");
    let (issues, optional) = req.compare(&next).unwrap();
    assert!(issues.is_empty());
    assert_eq!(optional, 1);
    let next = library("int optional(void) {return 2;}");
    let (issues, optional) = req.compare(&next).unwrap();
    assert_eq!(issues.len(), 1);
    assert_eq!(issues[0].name, b"value");
    assert_eq!(optional, 0);
}
