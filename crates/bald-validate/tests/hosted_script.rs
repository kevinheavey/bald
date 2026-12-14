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
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let script = "V1 { global: old; }; V2 { global: answer; local: *; } V1;";
    fs::write(dir.join("exports.map"), script).unwrap();
    let library = hosted::capture(
        dir,
        "gcc",
        "bfd",
        r#"
#include <stdio.h>
__attribute__((constructor)) static void init(void) {puts("init");}
__attribute__((noinline)) int helper(int n){return n+2;}
int old(int n){return n+1;}
int answer(int n){return helper(n)+1;}
"#,
        &[
            "-shared",
            "-fPIC",
            "-fsemantic-interposition",
            "-Wl,--version-script=exports.map,-soname,libdemo.so,--build-id=0x1234abcd",
        ],
    );
    validate_invocation(&library.invocation, &library.image).unwrap();
    let surface = bald_validate_provider::read(&library.image).unwrap();
    assert!(surface.lookup(b"helper", None).is_none());
    assert!(surface.lookup(b"answer", Some(b"V2")).is_some());
    assert!(surface.lookup(b"answer", Some(b"V1")).is_none());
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
