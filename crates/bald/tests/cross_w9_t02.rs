use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, readelf, sym_addr};
use bald_test_support_host_tools::clang_targets;

#[test]
fn sparc_l44_replaces_the_sign_bit_only_in_lld_mode() {
    let target = "sparc64-linux-gnu";
    let Some(t) = TestDir::with_tools(&[readelf(), "llvm-nm"]) else { return };
    if !clang_targets(&[target]) {
        return;
    }
    // Carry into H44. The final OR starts with simm13 = -4096, which
    // would set every bit above the low twelve of the address.
    let input = clang_object(
        &t.path("use.s"),
        ".text
.globl _start
_start:
sethi %h44(x+1), %l0
or %l0, %m44(x+1), %l0
sllx %l0, 12, %l0
.reloc ., R_SPARC_L44, x+1
.word 0xa0143000
",
        &["-target", target],
    );
    let def = clang_object(&t.path("def.s"), ".globl x\n.hidden x\n.set x,0x123fffffff\n", &["-target", target]);
    let partial = t.path("partial.o");
    let exe = t.path("exe");
    for (flavor, low) in [("ld.bfd", 0xa014_3000), ("ld.lld", 0xa014_2000)] {
        bald_ok(&partial, &["-flavor", flavor, "-r"], &[&input, &def]);
        bald_ok(&exe, &["-flavor", flavor], &[&partial]);
        let bytes = read_at_va(&exe, sym_addr(&exe, "_start"), 16);
        let words: Vec<_> = bytes.as_chunks::<4>().0.iter().copied().map(u32::from_be_bytes).collect();
        assert_eq!(words, [0x2100_4900, 0xa014_2000, 0xa12c_300c, low], "{flavor}");
    }
}
