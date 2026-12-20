//! C++ RTTI and dispatch through both local and provider function pointers.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_elf::parse_pie;
use std::fs;

const COMMON: &str = r#"
struct Base { virtual int read() const; };
struct Derived : Base { int read() const override; };
typedef int (*Sink)(const char *);
extern Sink callbacks[2];
extern Sink const sinks[2];
int run(const Base *, int);
"#;
const MAIN: &str = r#"
extern "C" int puts(const char*);
int Base::read() const { return 7; }
int Derived::read() const { return 13; }
int fallback(const char*) { return 9; }
Sink callbacks[2] = { fallback, puts };
Sink const sinks[2] = { puts, fallback };
int main() {
    Base b; Derived d;
    return run(&b, 0) != 7 || run(&d, 1) != 13;
}
"#;
const CALL: &str = r#"
int run(const Base *p, int i) {
    if ((dynamic_cast<const Derived *>(p) != nullptr) != (i != 0)) return -1;
    callbacks[i]("write");
    sinks[i]("read");
    return p->read();
}
"#;

#[test]
#[ignore = "requires g++, libstdc++ and glibc, Bald and the link_snapshot example"]
fn hosted_gnu_vtables() {
    check("g++", "bfd", false);
}

#[test]
#[ignore = "requires clang++, libstdc++ and glibc, Bald and the link_snapshot example"]
fn hosted_lld_vtables_with_packed_local_pointers() {
    check("clang++", "lld", true);
}

fn check(compiler: &str, driver: &str, packed: bool) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("call.cc");
    fs::write(&path, format!("{COMMON}{CALL}")).unwrap();
    let mut args = vec!["-pie", "-fPIC", "-Wl,--build-id=0x1234abcd", path.to_str().unwrap()];
    if packed {
        args.push("-Wl,-z,pack-relative-relocs");
    }
    let saved = hosted::link(compiler, driver, &format!("{COMMON}{MAIN}"), &args, b"read\nwrite\n");
    let report = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(report.dynamic_fields >= 8);
    let image = parse_pie(&saved.image).unwrap();
    assert_eq!(image.sections.iter().any(|s| s.name == b".relr.dyn"), packed);
    let cell = |name: &[u8], owner: &[u8], offset: u64| {
        let s = image.symbols.iter().find(|s| s.name == name).unwrap();
        let data = image.sections[s.section];
        assert_eq!(data.name, owner);
        let place = s.value + offset;
        (place, (data.offset + place - data.addr) as usize)
    };
    let rela = image.sections.iter().find(|s| s.name == b".rela.dyn").unwrap();
    let record = |addr: u64| {
        let index = rela.data.as_chunks::<24>().0.iter().position(|row| row[..8] == addr.to_le_bytes()).unwrap();
        rela.offset as usize + index * 24
    };
    let reject = |bad: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, bad).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "{err}");
    };
    // Two independently required writes of the very same provider address.
    let writable = record(cell(b"callbacks", b".data", 8).0);
    let constant = record(cell(b"sinks", b".data.rel.ro", 0).0);
    let mut bad = saved.image.clone();
    bad.copy_within(writable..writable + 8, constant);
    reject(&bad, "wrong imported pointer relocation");

    // Both imports have CXXABI_1.3, but only one implements single inheritance.
    let base = record(cell(b"_ZTI4Base", b".data.rel.ro", 0).0);
    let (ptr, initial) = cell(b"_ZTI7Derived", b".data.rel.ro", 0);
    let derived = record(ptr);
    let mut bad = saved.image.clone();
    bad.copy_within(base + 12..base + 16, derived + 12);
    reject(&bad, "wrong imported pointer relocation");
    // The input requires +16 in RELA. Only LLD applies it to the field.
    let mut bad = saved.image.clone();
    assert_eq!(bad[derived + 16..derived + 24], 16u64.to_le_bytes());
    assert_eq!(bad[initial..initial + 8], if driver == "lld" { 16u64 } else { 0 }.to_le_bytes());
    bad[derived + 16] = 8;
    if driver == "lld" {
        bad[initial] = 8;
    }
    reject(&bad, "wrong imported pointer relocation");
    // Preserve the loader record, damage just the initial word.
    bad[derived + 16] = 16;
    bad[initial] = 8;
    reject(&bad, "relocation type");

    // Redirect a local virtual method to the other valid implementation.
    // Keep the relative record consistent with the rewritten bytes.
    let (base, method) = cell(b"_ZTV4Base", b".data.rel.ro", 16);
    let (derived, target) = cell(b"_ZTV7Derived", b".data.rel.ro", 16);
    let mut bad = saved.image.clone();
    bad.copy_within(method..method + 8, target);
    if !packed {
        bad.copy_within(record(base) + 16..record(base) + 24, record(derived) + 16);
    }
    reject(&bad, "relocation type");
}

#[test]
#[ignore = "requires Clang, glibc, Bald and the link_snapshot example"]
fn lld_checks_an_imported_pointer_before_a_later_global_slot() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("stream.c");
    fs::write(&path, "#include <stdio.h>\nint stream(void){return stdout != NULL;}\n").unwrap();
    let saved = hosted::link(
        "clang",
        "lld",
        "extern int puts(const char*), stream(void);
         int (*volatile sink)(const char*)=puts;
         int main(void){return !stream() || sink(\"ok\")<0;}",
        &["-pie", "-fPIC", "-Wl,--build-id=0x1234abcd", path.to_str().unwrap()],
        b"ok\n",
    );
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let image = parse_pie(&saved.image).unwrap();
    let table = image.sections.iter().find(|s| s.name == b".rela.dyn").unwrap();
    let rows = table.data.as_chunks::<24>().0;
    let pointer = rows.iter().position(|r| r[8..12] == 1u32.to_le_bytes()).unwrap();
    let later = rows.iter().rposition(|r| r[8..12] == 6u32.to_le_bytes()).unwrap();
    assert!(later > pointer);
    let at = table.offset as usize;
    for (row, offset, reason) in
        [(pointer, 12, "wrong imported pointer relocation"), (later, 0, "invalid or duplicate GLOB_DAT")]
    {
        let mut bad = saved.image.clone();
        bad[at + row * 24 + offset] ^= 1;
        let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(reason)), "{err}");
    }
}
