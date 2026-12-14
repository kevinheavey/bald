//! A new default definition for link-time lookup must leave the existing
//! versioned requirement bound to the old implementation at load time.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::Replay;
use bald_validate_provider::{read, upgrade::functions};
use std::fs;
use std::process::Command;

fn library(current: bool) -> Replay {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("versions.map"), "DEMO_1 {}; DEMO_2 {};").unwrap();
    let default = if current { "@" } else { "@@" };
    let next = if current { "@@" } else { "@" };
    let source = format!(
        r#"
#include <stdio.h>
__attribute__((constructor)) static void init(void) {{puts("init");}}
int legacy(int n) {{ return n+1; }}
int current(int n) {{ return n+2; }}
__asm__(".symver legacy,answer{default}DEMO_1,remove");
__asm__(".symver current,answer{next}DEMO_2,remove");
"#
    );
    let saved = hosted::capture(
        dir,
        "gcc",
        "bfd",
        &source,
        &["-fPIC", "-shared", "-Wl,--version-script=versions.map,-soname,libdemo.so,--build-id=0x1234abcd"],
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    saved
}

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn preserve_explicit_requirement_across_default_change() {
    let old = library(false);
    let new = library(true);
    let exports = read(&new.image).unwrap();
    let legacy = exports.lookup(b"answer", Some(b"DEMO_1")).unwrap();
    let current = exports.lookup(b"answer", Some(b"DEMO_2")).unwrap();
    assert_ne!(legacy.symbol.value, current.symbol.value);
    assert_eq!(exports.lookup(b"answer", None).unwrap().row, current.row);
    assert!(!legacy.default && current.default);
    for (link, version, expected) in [(&old, b"DEMO_1", b"init\n41\n"), (&new, b"DEMO_2", b"init\n42\n")] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let so = dir.join("libdemo.so");
        fs::write(&so, &link.image).unwrap();
        let source = r#"
#include <stdio.h>
extern int answer(int);
int main(void){printf("%d\n",answer(40));}
"#;
        let mut app =
            hosted::capture(dir, "gcc", "bfd", source, &["-fPIE", "-pie", "./libdemo.so", "-Wl,--build-id=0x1234abcd"]);
        validate_invocation(&app.invocation, &app.image).unwrap();
        for provider in [&old, &new] {
            let req = functions(&app.image, &provider.image).unwrap();
            assert_eq!(req.len(), 1);
            assert_eq!(req[0].name, b"answer");
            assert_eq!(req[0].version, version);
            let export = read(&provider.image).unwrap().lookup(b"answer", Some(version)).unwrap();
            assert_eq!(req[0].definition, Some(export.row));
            fs::write(&so, &provider.image).unwrap();
            let result = Command::new(dir.join("app"))
                .env_clear()
                .env("LD_LIBRARY_PATH", dir)
                .env("LD_BIND_NOW", "1")
                .output()
                .unwrap();
            assert!(result.status.success(), "{result:?}");
            assert_eq!(result.stdout, expected);
        }
        // Both runtime providers work, but only one was the actual
        // default when this unqualified call was linked.
        let replacement = if version == b"DEMO_1" { &new } else { &old };
        let input = app.invocation.inputs.iter_mut().find(|f| f.path.ends_with("libdemo.so")).unwrap();
        assert_eq!(input.bytes.as_ref(), link.image);
        input.bytes = replacement.image.clone().into();
        let error = validate_invocation(&app.invocation, &app.image).unwrap_err();
        assert!(
            matches!(&error, Error::Contradiction(s) if s.contains("wrong required version or provider")),
            "{error}"
        );
    }
    let elf = bald_validate_elf::parse_pie(&new.image).unwrap();
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
    // These entries have equal hashes and no row-indexed uses. Exchanging
    // the complete symbol/version pairs is a legal alternative layout.
    let mut reordered = new.image.clone();
    for (name, width) in [(b".dynsym".as_slice(), 24), (b".gnu.version", 2)] {
        for i in 0..width {
            let base = section(name) + i;
            reordered.swap(base + legacy.row * width, base + current.row * width);
        }
    }
    validate_invocation(&new.invocation, &reordered).unwrap();
    let reordered_exports = read(&reordered).unwrap();
    let default = reordered_exports.lookup(b"answer", None).unwrap();
    assert_eq!(default.row, legacy.row);
    assert_eq!(default.symbol.value, current.symbol.value);

    // Keep both hashes, bodies, names and version indices. Exchanging
    // the two hidden bits creates a valid library with the wrong default.
    let mut swapped = new.image.clone();
    for row in [legacy.row, current.row] {
        swapped[section(b".gnu.version") + 2 * row + 1] ^= 0x80;
    }
    assert_eq!(read(&swapped).unwrap().lookup(b"answer", None).unwrap().row, legacy.row);
    let error = validate_invocation(&new.invocation, &swapped).unwrap_err();
    assert!(matches!(&error, Error::Contradiction(s) if s.contains("wrong shared export")), "{error}");
    let mut rebound = new.image.clone();
    let at = section(b".dynsym") + 24 * legacy.row + 8;
    let to = section(b".dynsym") + 24 * current.row + 8;
    for i in 0..16 {
        rebound.swap(at + i, to + i);
    }
    let error = validate_invocation(&new.invocation, &rebound).unwrap_err();
    assert!(matches!(&error, Error::Contradiction(s) if s.contains("wrong shared export")), "{error}");
}
