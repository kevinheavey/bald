//! `-n` and `-N` in LLD mode: a program that needs a shared library keeps
//! PT_INTERP and PT_PHDR and starts. LLD drops both headers, and its program
//! crashes. An image that needs no library loses them under `-n`, as in LLD.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;

const LOADER: &str = "/lib64/ld-linux-x86-64.so.2";

#[test]
fn an_unpaged_program_keeps_the_loader_that_its_library_needs() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && gnu_ld().is_file() && std::path::Path::new(LOADER).is_file(),
        "skipping: needs an x86-64 glibc host and GNU ld"
    );
    let t = AsmLinks::new();
    t.dso(&gnu_ld(), "libcode", ".text\n.globl code\n.type code,@function\ncode: mov $7,%eax\nret\n");
    let uses = t.obj("uses", ".text\n.globl _start\n_start: call code@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall\n");
    let alone = t.obj("alone", ".text\n.globl _start\n_start: mov $7,%edi\nmov $60,%eax\nsyscall\n");
    let lld = t.bald("ld.lld");
    let loader = format!("--dynamic-linker={LOADER}");
    for kind in ["-pie", "-no-pie"] {
        for option in ["-n", "-N"] {
            t.link_ok(&lld, &[option, "-Bdynamic", kind, &loader, "-rpath", "$ORIGIN", &uses, "./libcode.so"]);
            let headers = t.readelf("-lW");
            assert!(headers.contains("INTERP") && headers.contains("PHDR"), "{kind} {option}: {headers}");
            assert_eq!(t.exit_code("out"), Some(7), "{kind} {option}");
        }
    }
    t.link_ok(&lld, &["-n", "-pie", &loader, &alone]);
    let headers = t.readelf("-lW");
    assert!(!headers.contains("INTERP") && !headers.contains("PHDR"), "{headers}");
}
