#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, readelf_stdout, sym_addr, tools_available};

/// With -z nocopyreloc even a fixed executable leaves the packed fields
/// to the loader. Only the final value is narrow, never the RELA addend.
#[test]
fn sparc64_nocopyreloc_preserves_wide_addends_after_partial_link() {
    if !tools_available(&["clang", "llvm-nm", "llvm-readelf"]) {
        return;
    }
    let t = TestDir::new();
    let assemble = |name, src| clang_object(&t.path(name), src, &["-target", "sparc64-linux-gnu", "-fno-pic"]);
    let provider = assemble("provider.s", ".data\n.globl x\n.type x,@object\n.size x,8\nx: .quad 0\n");
    let lib = t.path("libx.so");
    bald_ok(&lib, &["-shared"], &[&provider]);
    let pad = assemble("pad.s", ".data\n.word 0x91929394\n");
    let fields = assemble(
        "fields.s",
        ".data\n.globl fields\nfields: .byte 0xab\n\
         .reloc ., R_SPARC_UA16, x-65537\n.short -1\n.byte 0xbc,0xcd\n\
         .reloc ., R_SPARC_UA32, x+4294967296\n.word -1\n.byte 0xde,0xef\n\
         .reloc ., R_SPARC_UA64, x-19\n.quad -1\n.byte 0xfa\n",
    );
    let part = t.path("part.o");
    bald_ok(&part, &["-r"], &[&pad, &fields]);
    let exe = t.path("exe");
    bald_ok(&exe, &["-e", "0", "-z", "nocopyreloc"], &[&part, &lib]);
    let base = sym_addr(&exe, "fields");
    assert_eq!(
        read_at_va(&exe, base, 20),
        [0xab, 0, 0, 0xbc, 0xcd, 0, 0, 0, 0, 0xde, 0xef, 0, 0, 0, 0, 0, 0, 0, 0, 0xfa]
    );
    let records = readelf_stdout(&["-rW"], &exe);
    for (offset, kind, sign, addend) in
        [(1, "R_SPARC_UA16", "-", "10001"), (5, "R_SPARC_UA32", "+", "100000000"), (11, "R_SPARC_UA64", "-", "13")]
    {
        assert!(
            records.lines().any(|line| {
                let cols: Vec<_> = line.split_whitespace().collect();
                matches!(cols.as_slice(), [addr, _, ty, _, "x", op, value]
                    if u64::from_str_radix(addr, 16) == Ok(base + offset)
                        && *ty == kind && *op == sign && *value == addend)
            }),
            "{records}"
        );
    }
}
