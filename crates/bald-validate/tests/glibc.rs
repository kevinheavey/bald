//! GNU static compiler links using the installed glibc startup and archives.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod hosted;

use bald_validate::{Error, validate_invocation};
use bald_validate_elf::parse;

const HEAP: &str = r#"
#include <stdlib.h>
_Thread_local volatile int count = 7;

int main(void) {
    int *volatile p = malloc(sizeof(*p));
    if (!p) return 1;
    *p = ++count;
    int result = *p;
    free(p);
    return result != 8;
}
"#;

#[test]
#[ignore = "requires GCC, static glibc, Bald and the link_snapshot example"]
fn compiler_driven_static_glibc() {
    let saved = hosted::link("gcc", "bfd", "int main(void) { return 0; }\n", &["-static"], b"");
    assert!(saved.invocation.gcc_plugin.is_some());
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(coverage.fields > 0 && coverage.frames > 0 && coverage.dynamic_fields > 0);
}

#[test]
#[ignore = "requires GCC, static glibc, Bald and the link_snapshot example"]
fn heap_and_tls_with_real_libc_resolvers() {
    // Keep an explicit literal build ID so a damaged field reaches the
    // relevant semantic check, independent of the capture digest.
    let saved = hosted::link("gcc", "bfd", HEAP, &["-static", "-Wl,--build-id=0x1234abcd"], b"");
    assert!(saved.invocation.gcc_plugin.is_some());
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = parse(&saved.image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let symbol = |name: &[u8]| out.symbols.iter().find(|s| s.name == name).unwrap();
    let reject = |image: &[u8], reason: &str| {
        let err = validate_invocation(&saved.invocation, image).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "{err}");
    };
    let change = |offset: u64, reason: &str| {
        let mut bad = saved.image.clone();
        bad[offset as usize] ^= 1;
        reject(&bad, reason);
    };

    let got = section(b".got");
    change(got.offset, "GOT relocation type");
    let tls = section(b".tdata");
    let count = symbol(b"count");
    assert_eq!(count.kind, 6);
    let at = tls.offset + count.value;
    assert_eq!(&saved.image[at as usize..at as usize + 4], &7i32.to_le_bytes());
    change(at, "unrelocated byte");

    let stub = section(b".iplt");
    for delta in [0, 4, 6, 15] {
        change(stub.offset + delta, "invalid IPLT instruction");
    }
    let slots = section(b".igot");
    let rela = section(b".rela.iplt");
    assert_eq!(coverage.dynamic_fields, rela.data.len() / 24);
    let word = |bytes: &[u8]| u64::from_le_bytes(bytes.try_into().unwrap());
    let resolver = word(&slots.data[..8]);
    assert!(out.symbols.iter().any(|s| s.kind == 10 && s.value == resolver));
    assert_eq!(word(&rela.data[16..24]), resolver);
    let code = section(b".text");
    change(code.offset + resolver - code.addr, "unrelocated byte");

    // Redirect both the live IGOT word and its IRELATIVE addend to a
    // different valid resolver. The calling objects still require this one.
    let alternate = slots.data.as_chunks::<8>().0.iter().find(|v| word(*v) != resolver).unwrap();
    let mut bad = saved.image.clone();
    for at in [slots.offset, rela.offset + 16] {
        bad[at as usize..at as usize + 8].copy_from_slice(alternate);
    }
    reject(&bad, "missing IPLT entry");

    let sites = bald_validate_frames::initial_pc_sites(&out).unwrap();
    let (index, initial_pc) = sites[&symbol(b"main").value];
    change(out.sections[index].offset + initial_pc + 4, "wrong range");
}

#[test]
#[ignore = "requires GCC, static glibc, Bald and the link_snapshot example"]
fn static_glibc_with_section_gc() {
    // The full puts path introduces aligned all-zero constants and distinct
    // copies of the same string, in addition to the libc startup objects.
    let source = "#include <stdio.h>\nint main(void) { puts(\"Hello\"); }\n";
    let args = ["-static", "-Wl,--build-id=0x1234abcd,--gc-sections"];
    let saved = hosted::link("gcc", "bfd", source, &args, b"Hello\n");
    assert!(saved.invocation.gcc_plugin.is_some() && saved.invocation.gc_sections);
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(coverage.fields > 0 && coverage.frames > 0 && coverage.dynamic_fields > 0);
    let out = parse(&saved.image).unwrap();
    let puts = out.symbols.iter().find(|s| s.name == b"puts").unwrap();
    let text = out.sections[puts.section];
    let mut bad = saved.image.clone();
    bad[(text.offset + puts.value - text.addr) as usize] ^= 1;
    let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("unrelocated byte")), "{err}");
}
