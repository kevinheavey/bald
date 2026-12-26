use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, readelf, sym_addr};
use bald_test_support_host_tools::clang_targets;

#[test]
fn sparc_split_borrow_uses_the_linker_specific_immediate_width() {
    let target = "sparc64-linux-gnu";
    let Some(t) = TestDir::with_tools(&[readelf(), "llvm-nm"]) else { return };
    if !clang_targets(&[target]) {
        return;
    }
    // Borrow from bit 42 through bit 32. Seed both OR instructions with
    // simm13 = -1 so stale sign bits change the reconstructed constant.
    let input = clang_object(
        &t.path("use.s"),
        ".text
.globl _start
_start:
.reloc .,R_SPARC_HH22,x-2
.word 0x213fffff
.reloc .,R_SPARC_HM10,x-2
.word 0xa0143fff
.reloc .,R_SPARC_LM22,x-2
.word 0x23000000
.reloc .,R_SPARC_LO10,x-2
.word 0xa2147fff
",
        &["-target", target],
    );
    let def = clang_object(&t.path("def.s"), ".globl x\n.set x,0x40000000000\n", &["-target", target]);
    let first = t.path("first.o");
    let second = t.path("second.o");
    let exe = t.path("exe");
    for (flavor, extra) in [("ld.bfd", 0x1c00), ("ld.lld", 0)] {
        bald_ok(&first, &["-flavor", flavor, "-r"], &[&input]);
        bald_ok(&second, &["-flavor", flavor, "-r"], &[&first, &def]);
        bald_ok(&exe, &["-flavor", flavor], &[&second]);
        let bytes = read_at_va(&exe, sym_addr(&exe, "_start"), 16);
        let words: Vec<_> = bytes.as_chunks::<4>().0.iter().copied().map(u32::from_be_bytes).collect();
        assert_eq!(words, [0x2100_0000, 0xa014_23ff | extra, 0x233f_ffff, 0xa214_63fe | extra], "{flavor}");
    }
}
