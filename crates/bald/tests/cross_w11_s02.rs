use bald_test_support_base::elf_tools::{bald_ok, readelf_stdout};
use bald_test_support_elf::aarch64::A;
use bald_test_support_elf::elf_metadata::relocation_symbol_shape;

#[test]
fn symbolic_functions_keeps_each_ifunc_pointer_interposable() {
    let Some(t) = A::with_tools() else { return };
    let pointers = t.cc(
        "pointers.s",
        ".globl f\n.type f,%gnu_indirect_function\nf: adr x0,impl\nret\nimpl: ret\n\
         .weak g\n.set g,f\n.data\n.quad f,g\n",
    );
    // A call to either alias must not decide how the loader fills either word.
    for call in ["", "bl f", "bl g"] {
        let other = t.cc("other.s", &format!(".text\n{call}\n"));
        let so = t.path("lib.so");
        bald_ok(&so, &["-shared", "-Bsymbolic-functions"], &[&pointers, &other]);
        let relocs = readelf_stdout(&["-Wr"], &so);
        assert_eq!(
            relocation_symbol_shape(&relocs, "R_AARCH64_ABS64"),
            ["rel R_AARCH64_ABS64 f", "rel R_AARCH64_ABS64 g"],
            "call {call:?}: {relocs}"
        );
    }
}
