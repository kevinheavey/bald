#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr, tools_available};
use bald_test_support_drivers::write_fixture;

#[test]
fn gnu_call_keeps_the_entry_captured_before_reassignment() {
    if !tools_available(&["clang", "llvm-nm"]) {
        return;
    }
    let t = TestDir::new();
    let object = clang_object(
        &t.path("call.s"),
        r#"
.abiversion 2
.text
.globl _start, f, g
_start:
 bl outer
 nop
 li 0,1
 sc
.type f,@function
f:
 li 3,42
 blr
 li 3,99
 blr
.type g,@function
g:
 nop
 nop
.localentry g,8
 li 3,7
 blr
"#,
        &["-target", "powerpc64le-linux-gnu"],
    );
    let script = write_fixture(t.path("aliases.ld"), "inner = f; outer = inner; inner = g;\n");
    let image = t.path("image");
    bald_ok(&image, &["-flavor", "ld.bfd"], &[&object, &script]);
    let call = sym_addr(&image, "_start");
    let word = u32::from_le_bytes(read_at_va(&image, call, 4).try_into().unwrap());
    assert_eq!(word, 0x4800_0001 | u32::try_from(sym_addr(&image, "f") - call).unwrap());
}
