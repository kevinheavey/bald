//! Derive public names and the version ancestry from a GNU library script.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;

use bald_validate::{Error, validate_invocation};
use std::fs;
use std::process::Command;

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn version_parent_and_private_helper() {
    check_library("bfd");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn lld_version_node_excludes_private_helper() {
    check_library("lld");
}

fn check_library(driver: &str) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let script = "V1 { global: old; }; V2 { global: answer; local: *; } V1;";
    fs::write(dir.join("exports.map"), script).unwrap();
    let mut options = vec![
        "-shared",
        "-fPIC",
        "-fsemantic-interposition",
        "-Wl,--version-script=exports.map,-soname,libdemo.so,--build-id=0x1234abcd",
    ];
    if driver == "lld" {
        options.extend([
            "-fno-use-linker-plugin",
            "-Wl,-z,defs,-z,text,-z,nocopyreloc,-z,pack-relative-relocs,--gc-sections,-z,relro,-z,now",
        ]);
    }
    let library = hosted::capture(
        dir,
        "gcc",
        driver,
        r#"
#include <stdio.h>
__attribute__((constructor)) static void init(void) {puts("init");}
__attribute__((noinline)) int helper(int n){return n+2;}
int old(int n){return n+1;}
int answer(int n){return helper(n)+1;}
"#,
        &options,
    );
    validate_invocation(&library.invocation, &library.image).unwrap();
    let surface = bald_validate_provider::read(&library.image).unwrap();
    assert!(surface.lookup(b"helper", None).is_none());
    assert!(surface.lookup(b"answer", Some(b"V2")).is_some());
    assert!(surface.lookup(b"answer", Some(b"V1")).is_none());
    assert_eq!(surface.lookup(b"V1", None).is_some(), driver == "bfd");
    // A valid node with the wrong index must fail even if the name and body still match.
    let row = surface.lookup(b"answer", Some(b"V2")).unwrap().row;
    let elf = bald_validate_elf::parse_pie(&library.image).unwrap();
    let section = elf.sections.iter().find(|s| s.name == b".gnu.version").unwrap();
    let offset = section.offset as usize + 2 * row;
    let mut wrong = library.image.clone();
    wrong[offset..offset + 2].copy_from_slice(&2_u16.to_le_bytes());
    let err = validate_invocation(&library.invocation, &wrong).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong shared export version")), "{err:?}");
    let client = tempfile::tempdir().unwrap();
    fs::write(client.path().join("libdemo.so"), &library.image).unwrap();
    let app = hosted::capture(
        client.path(),
        "gcc",
        "bfd",
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
extern int answer(int), old(int);
int main(void) {
    int (*api)(int)=dlvsym(RTLD_DEFAULT, "answer", "V2");
    return !api || api(4)!=7 || answer(5)!=8 || old(6)!=7 ||
           dlsym(RTLD_DEFAULT, "helper")!=0;
}
"#,
        &["-fPIE", "-pie", "./libdemo.so"],
    );
    validate_invocation(&app.invocation, &app.image).unwrap();
    let result =
        Command::new(client.path().join("app")).env_clear().env("LD_LIBRARY_PATH", client.path()).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    // Asking for a public helper must fail even though its body exists.
    let mut invocation = library.invocation;
    invocation.version_script.as_mut().unwrap().1 = script.replace("local: *;", "helper;").as_bytes().into();
    let err = validate_invocation(&invocation, &library.image).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("missing executable export")), "{err:?}");
}
