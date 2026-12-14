#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_dynsym::{HashStyle, Library, Request, check};
use bald_validate_elf::{Elf, ReadError, Section, parse, parse_pie};
use std::fs;
use std::path::Path;
use std::process::Command;

const API: &str = r#"
.text
.globl left
.type left,@function
left: mov $1, %eax
ret
.size left,.-left
.globl right
.type right,@function
right: mov $2, %eax
ret
.size right,.-right
.weak custom
.type custom,@function
custom: ret
.size custom,.-custom
.globl private
.hidden private
.type private,@function
private: ret
.size private,.-private
.globl local_api
.protected local_api
.type local_api,@function
local_api: ret
.size local_api,.-local_api
.data
.globl ptr
.type ptr,@object
ptr: .long 1
.size ptr,.-ptr
.section .note.GNU-stack,"",@progbits
"#;

const VERSIONED: &str = r#"
.globl left
.type left,@function
left: mov $1, %eax
ret
.size left,.-left
.symver left, public@V1,remove
.globl right
.type right,@function
right: mov $2, %eax
ret
.size right,.-right
.symver right, public@@V2,remove
.section .note.GNU-stack,"",@progbits
"#;

const CLIENT: &str = r#"
.globl _start
.text
.symver old,public@V1
_start:
  call old@PLT
  call public@PLT
  ret
.section .note.GNU-stack,"",@progbits
"#;

const NODES: &[u8] = b"V1 {}; V2 {};";
const EXACT: &[u8] = b"V1 { global: left; custom; }; V2 { global: right; local_api; local: *; };";

fn run(dir: &Path, cmd: &mut Command) {
    let output = cmd.current_dir(dir).output().unwrap();
    assert!(output.status.success(), "{cmd:?}: {output:?}");
}

fn assemble(dir: &Path, source: &str, name: &str) -> Vec<u8> {
    fs::write(dir.join("input.s"), source).unwrap();
    run(dir, Command::new("as").args(["--64", "-o", name, "input.s"]));
    fs::read(dir.join(name)).unwrap()
}

fn linker() -> Command {
    if let Some(path) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") {
        let mut cmd = Command::new(fs::canonicalize(path).unwrap());
        cmd.args(["--no-fork", "--threads=1", "--no-incremental"]);
        cmd
    } else {
        let mut cmd = Command::new("ld.bfd");
        cmd.args(["--no-dynamic-linker", "-z", "separate-code"]);
        cmd
    }
}

fn request(hashes: HashStyle, script: Option<&[u8]>) -> Request<'_> {
    Request {
        hashes,
        soname: b"libv.so",
        version_script: script,
        version_symbols: std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none(),
    }
}

fn build(dir: &Path, source: &str, request: Request<'_>) -> (Vec<u8>, Vec<u8>) {
    let input = assemble(dir, source, "lib.o");
    let mut ld = linker();
    let hash = match request.hashes {
        HashStyle::Both => "--hash-style=both",
        HashStyle::Sysv => "--hash-style=sysv",
        HashStyle::Gnu => "--hash-style=gnu",
    };
    if let Some(script) = request.version_script {
        fs::write(dir.join("version.map"), script).unwrap();
        ld.arg("--version-script=version.map");
    }
    run(dir, ld.args(["--build-id=none", "-shared", "-soname", "libv.so", hash, "-o", "libv.so", "lib.o"]));
    (input, fs::read(dir.join("libv.so")).unwrap())
}

fn section<'a>(image: &Elf<'a>, name: &[u8]) -> Section<'a> {
    *image.sections.iter().find(|s| s.name == name).unwrap()
}

// Single ordinary object with no discarded, reordered or merged sections.
fn validate<'a>(input: &[u8], output: &'a [u8], request: Request<'_>) -> Result<Library<'a>, ReadError> {
    let object = parse(input)?;
    let image = parse_pie(output)?;
    let location = |_: usize, i: usize| {
        let name = object.sections[i].name;
        image.sections.iter().enumerate().find(|(_, s)| s.name == name).map(|(i, s)| (i, s.addr))
    };
    check(std::slice::from_ref(&object), &image, location, request)
}

#[test]
fn direct_definitions_visibility_and_exact_script_names() {
    let tmp = tempfile::tempdir().unwrap();
    for hashes in [HashStyle::Both, HashStyle::Gnu, HashStyle::Sysv] {
        for script in [None, Some(EXACT)] {
            let req = request(hashes, script);
            let (input, output) = build(tmp.path(), API, req);
            let library = validate(&input, &output, req).unwrap();
            assert_eq!(library.soname(), b"libv.so");
            assert!(library.lookup(b"private", None).is_none());
            assert_eq!(library.lookup(b"custom", None).unwrap().symbol.bind, 2);
            assert_eq!(library.lookup(b"local_api", None).unwrap().symbol.vis, 3);
            assert_eq!(library.lookup(b"ptr", None).is_some(), script.is_none());
            assert_eq!(library.lookup(b"left", None).unwrap().version, script.map(|_| b"V1".as_slice()));
            assert_eq!(library.lookup(b"right", None).unwrap().version, script.map(|_| b"V2".as_slice()));
            assert!(library.lookup(b"right", Some(b"V1")).is_none());
            let other = Request { soname: b"libw.so", ..req };
            assert!(validate(&input, &output, other).is_err());
        }
    }
}

fn number(bytes: &[u8], start: usize) -> usize {
    u32::from_le_bytes(bytes[start..start + 4].try_into().unwrap()) as usize
}

fn name_at(strings: &[u8], index: usize) -> &[u8] {
    strings[index..].split(|&b| b == 0).next().unwrap()
}

#[test]
fn client_requests_default_and_nondefault_definitions() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let req = request(HashStyle::Both, Some(NODES));
    let (input, output) = build(dir, VERSIONED, req);
    let library = validate(&input, &output, req).unwrap();
    let old = library.lookup(b"public", Some(b"V1")).unwrap();
    let current = library.lookup(b"public", None).unwrap();
    assert_eq!(current.version, Some(b"V2".as_slice()));
    assert!(!old.default && current.default);
    assert_eq!(current.symbol.value, old.symbol.value + 6);
    assemble(dir, CLIENT, "client.o");
    run(dir, linker().args(["-pie", "--build-id=none", "-e", "_start", "-o", "app", "client.o", "libv.so"]));
    let bytes = fs::read(dir.join("app")).unwrap();
    let image = parse_pie(&bytes).unwrap();
    let needs = section(&image, b".gnu.version_r").data;
    let strings = section(&image, b".dynstr").data;
    assert_eq!(name_at(strings, number(needs, 4)), library.soname());
    let versions = section(&image, b".gnu.version").data;
    let symbols = section(&image, b".dynsym").data;
    let half = |bytes: &[u8]| u16::from_le_bytes(bytes[..2].try_into().unwrap());
    // An independent probe of this fixture's two requested versions.
    // The full client dispatch and dependency order are separate checks.
    let mut selected = Vec::new();
    for (row, symbol) in symbols.as_chunks::<24>().0.iter().enumerate().skip(1) {
        let name = name_at(strings, number(symbol, 0));
        let index = half(&versions[2 * row..]);
        let aux = needs[16..].as_chunks::<16>().0.iter().find(|a| half(&a[6..]) == index).unwrap();
        let version = name_at(strings, number(aux, 8));
        selected.push(library.lookup(name, Some(version)).unwrap().symbol.value);
    }
    selected.sort_unstable();
    assert_eq!(selected, [old.symbol.value, current.symbol.value]);
}

#[test]
fn each_lookup_path_must_reach_every_export() {
    let tmp = tempfile::tempdir().unwrap();
    let req = request(HashStyle::Both, None);
    let (input, output) = build(tmp.path(), API, req);
    let library = validate(&input, &output, req).unwrap();
    assert_eq!(library.exports().len(), 5);
    let image = parse_pie(&output).unwrap();
    let sysv = section(&image, b".hash");
    let gnu = section(&image, b".gnu.hash");
    let sysv_buckets = number(sysv.data, 0);
    let gnu_buckets = number(gnu.data, 0);
    let gnu_heads = 16 + number(gnu.data, 8) * 8;
    let chain = gnu_heads + gnu_buckets * 4;
    for (section, start, end, reason) in [
        (sysv, 8, 8 + sysv_buckets * 4, "SysV"),
        (gnu, 16, gnu_heads, "bloom"),
        (gnu, gnu_heads, chain, "GNU"),
        (gnu, chain, gnu.data.len(), "GNU"),
    ] {
        // Leave the entire .dynsym and the other hash table intact.
        let mut bad = output.clone();
        let at = section.offset as usize;
        bad[at + start..at + end].fill(0);
        let err = validate(&input, &bad, req).unwrap_err();
        assert!(matches!(&err, ReadError::Malformed(s) if s.contains(reason)), "{err}");
    }
    let mut cycle = output.clone();
    let at = sysv.offset as usize + 8 + sysv_buckets * 4 + 4;
    cycle[at..at + 4].copy_from_slice(&1u32.to_le_bytes());
    assert!(matches!(validate(&input, &cycle, req), Err(ReadError::Malformed(s)) if s.contains("repeated")));
}

#[test]
fn version_and_dynamic_row_mutations_are_rejected() {
    let tmp = tempfile::tempdir().unwrap();
    let req = request(HashStyle::Both, Some(NODES));
    let (input, output) = build(tmp.path(), VERSIONED, req);
    let image = parse_pie(&output).unwrap();
    let library = validate(&input, &output, req).unwrap();
    let old = library.lookup(b"public", Some(b"V1")).unwrap().row;
    let symbols = section(&image, b".dynsym");
    for (name, offset) in [
        (b".gnu.version".as_slice(), 2 * old + 1),
        (b".gnu.version_d", 28 + 8),
        (b".gnu.version_d", 28 + 20),
        (b".dynstr", number(symbols.data, old * 24)),
        (b".dynsym", old * 24 + 4),
        (b".dynsym", old * 24 + 5),
        (b".dynsym", old * 24 + 6),
        (b".dynsym", old * 24 + 8),
        (b".dynsym", old * 24 + 16),
    ] {
        let mut bad = output.clone();
        bad[section(&image, name).offset as usize + offset] ^= 0x80;
        assert!(validate(&input, &bad, req).is_err(), "accepted {name:?}+{offset}");
    }
}

#[test]
fn version_policy_comes_from_the_requested_script() {
    let tmp = tempfile::tempdir().unwrap();
    let req = request(HashStyle::Both, Some(EXACT));
    let (input, output) = build(tmp.path(), API, req);
    let alternative = b"V1 { global: right; custom; }; V2 { global: left; local_api; local : *; };";
    let changed = Request { version_script: Some(alternative), ..req };
    let err = validate(&input, &output, changed).unwrap_err();
    assert!(matches!(err, ReadError::Malformed(s) if s.contains("unexpected dynamic symbol or version")));
    for unsupported in [
        b"V1 { global: left*; };".as_slice(),
        b"V1 {}; V2 {} V2;",
        b"V1 {} V2; V2 {};",
        b"V1 {}; V2 {} V1 V1;",
        b"V1 { local: left*; };",
        b"V1 { left; local: *; };",
        b"V1 { global: left; local: left; };",
        b"V1 {}; V1 {};",
        b"V1 { global: left; }; V2 { global: left; };",
        b"V1 { global: left; left; };",
        b"V1 { local: *; }; V2 { local: *; };",
    ] {
        let other = Request { version_script: Some(unsupported), ..req };
        assert!(matches!(validate(&input, &output, other), Err(ReadError::Unsupported(_))));
    }
}

#[test]
fn local_rules_and_exact_version_parents() {
    let tmp = tempfile::tempdir().unwrap();
    let source = API.replace("custom", "_helper");
    let map = b"V1 { global: left; local: ptr; _*; }; V2 { right; } V1; V3 { local_api; } V2;";
    let req = request(HashStyle::Both, Some(map));
    let (input, output) = build(tmp.path(), &source, req);
    let library = validate(&input, &output, req).unwrap();
    assert!(library.lookup(b"ptr", None).is_none());
    assert!(library.lookup(b"_helper", None).is_none());
    assert!(library.lookup(b"right", Some(b"V2")).is_some());
    assert!(library.lookup(b"right", Some(b"V1")).is_none());
    // Replace the last parent with the name of another valid node. All
    // exported symbols, hashes, version indices and lookup results agree.
    let image = parse_pie(&output).unwrap();
    let defs = section(&image, b".gnu.version_d");
    if !req.version_symbols {
        assert_eq!(defs.size, 4 * 28);
        return;
    }
    let last = defs.offset as usize + 28 * 2 + 36;
    let mut bad = output.clone();
    bad[last + 28..last + 32].copy_from_slice(&defs.data[28 + 20..28 + 24]);
    let err = validate(&input, &bad, req).unwrap_err();
    assert!(matches!(err, ReadError::Malformed(s) if s.contains("wrong parent")));
    for field in [6, 16, 24, 32] {
        let mut bad = output.clone();
        bad[last + field] ^= 1;
        assert!(matches!(validate(&input, &bad, req), Err(ReadError::Malformed(_))));
    }
}
