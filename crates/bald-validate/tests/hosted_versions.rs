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
    // Like liblzma_linux.map, put the wildcard in an early node and
    // list the same public name under each explicit .symver definition.
    let map = if current {
        "DEMO_1 { global: answer; local: *; }; DEMO_2 { global: answer; } DEMO_1;"
    } else {
        "DEMO_1 {}; DEMO_2 {};"
    };
    fs::write(dir.join("versions.map"), map).unwrap();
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
    let mut args =
        vec!["-fPIC", "-shared", "-Wl,--version-script=versions.map,-soname,libdemo.so,--build-id=0x1234abcd"];
    let source = if current {
        // Pull the two aliases via a distinct, hidden member definition.
        fs::write(
            dir.join("versions.c"),
            source
                + r#"
__attribute__((visibility("hidden"))) int pull(void){return 9;}
"#,
        )
        .unwrap();
        let compile = Command::new("gcc").current_dir(dir).args(["-O2", "-fPIC", "-c", "versions.c"]).status().unwrap();
        assert!(compile.success());
        assert!(
            Command::new("ar").current_dir(dir).args(["rcs", "versions.a", "versions.o"]).status().unwrap().success()
        );
        args.push("versions.a");
        r#"extern int pull(void) __attribute__((visibility("hidden")));
__attribute__((visibility("hidden"))) int anchor(void){return pull();}"#
            .into()
    } else {
        fs::write(dir.join("caller.c"), "extern int answer(int); int caller(int n){return answer(n);}").unwrap();
        assert!(
            Command::new("gcc").current_dir(dir).args(["-O2", "-fPIC", "-c", "caller.c"]).status().unwrap().success()
        );
        args.push("caller.o");
        source
    };
    let saved = hosted::capture(dir, "gcc", "bfd", &source, &args);
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    if current {
        // Even a member that would not be pulled can compete for the
        // default version's plain name. The selection proof excludes it.
        fs::write(dir.join("unused.c"), "int answer(int n){return n;}").unwrap();
        assert!(Command::new("gcc").current_dir(dir).args(["-c", "unused.c"]).status().unwrap().success());
        assert!(
            Command::new("ar").current_dir(dir).args(["rcs", "versions.a", "unused.o"]).status().unwrap().success()
        );
        let mut changed = saved.invocation.clone();
        let archive = changed.inputs.iter_mut().find(|i| i.path.ends_with("versions.a")).unwrap();
        archive.bytes = fs::read(dir.join("versions.a")).unwrap().into();
        let error = validate_invocation(&changed, &saved.image).unwrap_err();
        assert!(matches!(&error,Error::Unsupported(s) if s.contains("versioned export participates")), "{error}");
    }
    saved
}

#[test]
#[ignore = "requires GCC, GNU ar, glibc, Bald and link_snapshot"]
fn preserve_explicit_requirement_across_default_change() {
    let old = library(false);
    let new = library(true);
    // A plain call in a different object must use the default row. A
    // compatibility row may have the same name and hash but different code.
    let exports = read(&old.image).unwrap();
    let selected = exports.lookup(b"answer", None).unwrap().row;
    let other = exports.lookup(b"answer", Some(b"DEMO_2")).unwrap().row;
    let elf = bald_validate_elf::parse_pie(&old.image).unwrap();
    let calls = elf.sections.iter().find(|s| s.name == b".rela.plt").unwrap();
    let index =
        calls.data.as_chunks::<24>().0.iter().position(|row| row[12..16] == (selected as u32).to_le_bytes()).unwrap();
    let at = calls.offset as usize + index * 24 + 12;
    let mut wrong = old.image.clone();
    wrong[at..at + 4].copy_from_slice(&(other as u32).to_le_bytes());
    assert!(matches!(validate_invocation(&old.invocation, &wrong), Err(Error::Contradiction(_))));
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

#[test]
#[ignore = "requires GCC, glibc, Bald and link_snapshot"]
fn versioned_data_aliases_survive_independent_load_biases() {
    for packed in [false, true] {
        data_aliases(packed);
    }
}

fn data_aliases(packed: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("versions.map"), "DATA_1 { global: items; alternate; };").unwrap();
    let provider = hosted::capture(
        dir,
        "gcc",
        "bfd",
        r#"
#include <stdio.h>
__attribute__((constructor)) static void init(void){puts("init");}
long items[2]={3,11};
extern long alternate[2] __attribute__((alias("items")));
static long hidden=7;
long *volatile self=&hidden;
"#,
        &["-fPIC", "-shared", "-Wl,--version-script=versions.map,-soname,libdemo.so,--build-id=0x1234abcd"],
    );
    validate_invocation(&provider.invocation, &provider.image).unwrap();
    let library = read(&provider.image).unwrap();
    let item = library.lookup(b"items", Some(b"DATA_1")).unwrap();
    let alias = library.lookup(b"alternate", Some(b"DATA_1")).unwrap();
    assert_ne!(item.row, alias.row);
    assert_eq!(item.symbol.value, alias.symbol.value);

    let app = tempfile::tempdir().unwrap();
    let dir = app.path();
    fs::write(dir.join("libdemo.so"), &provider.image).unwrap();
    let mut args = vec!["-fPIC", "-pie", "./libdemo.so", "-Wl,--build-id=0x1234abcd"];
    if packed {
        args.push("-Wl,-z,pack-relative-relocs");
    }
    let saved = hosted::capture(
        dir,
        "gcc",
        "bfd",
        r#"
#include <stdio.h>
extern long items[],alternate[];
static long hidden=13;
static long *volatile self=&hidden;
long *volatile left=items+1;
long *volatile right=alternate+1;
int main(void){printf("%ld %ld %d\n",*self,*left,left==right);}
"#,
        &args,
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let result = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"init\n13 11 1\n");

    // Independently apply just the verified fixture's pointer writes.
    // Change one bias at a time so a mistaken choice of module is visible.
    let executable = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let shared = bald_validate_elf::parse_pie(&provider.image).unwrap();
    let rela = executable.sections.iter().find(|s| s.name == b".rela.dyn").unwrap();
    let symbol_at = |name: &[u8]| {
        let site = executable.symbols.iter().find(|s| s.name == name).unwrap().value;
        let index = rela.data.as_chunks::<24>().0.iter().position(|r| r[..8] == site.to_le_bytes()).unwrap();
        rela.offset as usize + index * 24 + 12
    };
    // The two addresses happen to agree, so even running this mutant
    // would miss the swapped name. Binding is checked per input site.
    let mut bad = saved.image.clone();
    let (left, right) = (symbol_at(b"left"), symbol_at(b"right"));
    bad[left..left + 4].copy_from_slice(&saved.image[right..right + 4]);
    assert_ne!(bad, saved.image);
    let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
    assert!(matches!(&err,Error::Contradiction(s) if s.contains("wrong imported pointer")), "{err}");

    // GNU mode carries +8 only in RELA. Reject both a stale in-place
    // addend and a changed loader addend, independently of symbol identity.
    let site = executable.symbols.iter().find(|s| s.name == b"left").unwrap().value;
    let data = executable.sections.iter().find(|s| s.name == b".data").unwrap();
    let at = (data.offset + site - data.addr) as usize;
    assert_eq!(saved.image[at..at + 8], [0; 8]);
    let mut bad = saved.image.clone();
    bad[at..at + 8].copy_from_slice(&8u64.to_le_bytes());
    let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
    assert!(matches!(&err,Error::Contradiction(s) if s.contains("expected target")), "{err}");
    let mut bad = saved.image.clone();
    bad[left + 4..left + 12].fill(0);
    let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
    assert!(matches!(&err,Error::Contradiction(s) if s.contains("wrong imported pointer")), "{err}");

    let mut packed_sites = Vec::new();
    if packed {
        let section = |name: &[u8]| executable.sections.iter().find(|s| s.name == name).unwrap();
        let relr = section(b".relr.dyn");
        // Expand the bitmap independently of the checker. A set bit uses
        // the in-place addend, unlike an explicit RELATIVE relocation.
        let mut cursor = 0;
        for word in relr.data.as_chunks::<8>().0 {
            let entry = u64::from_le_bytes(*word);
            if entry & 1 == 0 {
                packed_sites.push(entry);
                cursor = entry + 8;
            } else {
                for bit in 1..64 {
                    if entry & (1 << bit) != 0 {
                        packed_sites.push(cursor);
                    }
                    cursor += 8;
                }
            }
        }
        let import = executable.symbols.iter().find(|s| s.name == b"left").unwrap();
        for target in [import.value, section(b".text").addr] {
            let mut wrong = saved.image.clone();
            let at = relr.offset as usize;
            wrong[at..at + 8].copy_from_slice(&target.to_le_bytes());
            let err = validate_invocation(&saved.invocation, &wrong).unwrap_err();
            assert!(matches!(&err,Error::Contradiction(s) if s.contains("unexpected RELR site")), "{err}");
        }
    }
    for (main_base, dso_base) in
        [(0x400000_u64, 0x7500_0000_0000_u64), (0x5500_0000_0000, 0x7500_0000_0000), (0x400000, 0x6800_0000_0000)]
    {
        for (image, bias) in [(&executable, main_base), (&shared, dso_base)] {
            let section = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap().data;
            let value = |name: &[u8]| image.symbols.iter().find(|s| s.name == name).unwrap().value;
            let symbols = section(b".dynsym").as_chunks::<24>().0;
            let applied = |site: &[u8]| {
                if packed && bias == main_base && site == b"self" {
                    assert_eq!(packed_sites.iter().filter(|&&at| at == value(site)).count(), 1);
                    let data = image.sections.iter().find(|s| s.name == b".data").unwrap();
                    let at = (value(site) - data.addr) as usize;
                    return bias + u64::from_le_bytes(data.data[at..at + 8].try_into().unwrap());
                }
                let row = section(b".rela.dyn")
                    .as_chunks::<24>()
                    .0
                    .iter()
                    .find(|r| r[..8] == value(site).to_le_bytes())
                    .unwrap();
                let addend = i64::from_le_bytes(row[16..].try_into().unwrap());
                let base = match u32::from_le_bytes(row[8..12].try_into().unwrap()) {
                    8 => bias, // RELATIVE
                    1 => {
                        // absolute via a versioned symbol
                        let sym = symbols[u32::from_le_bytes(row[12..16].try_into().unwrap()) as usize];
                        let name = bald_validate_elf::dynamic::string(
                            section(b".dynstr"),
                            u32::from_le_bytes(sym[..4].try_into().unwrap()),
                        )
                        .unwrap();
                        dso_base + library.lookup(name, Some(b"DATA_1")).unwrap().symbol.value
                    }
                    other => panic!("unexpected pointer kind {other}"),
                };
                base.checked_add_signed(addend).unwrap()
            };
            assert_eq!(applied(b"self"), bias + value(b"hidden"));
            if bias == main_base {
                assert_eq!(applied(b"left"), dso_base + item.symbol.value + 8);
                assert_eq!(applied(b"right"), applied(b"left"));
            }
        }
    }
}
