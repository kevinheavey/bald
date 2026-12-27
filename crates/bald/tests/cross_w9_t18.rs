#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr, tools_available};
use bald_test_support_drivers::write_fixture;

#[test]
fn gnu_script_alias_chain_enters_at_the_local_entry() {
    if !tools_available(&["clang", "llvm-nm"]) {
        return;
    }
    let t = TestDir::new();
    let object = clang_object(
        &t.path("call.s"),
        r#"
.abiversion 2
.text
.globl _start, f
.type _start,@function
_start:
 addis 2,12,(.TOC.-_start)@ha
 addi 2,2,(.TOC.-_start)@l
.localentry _start,8
 li 12,0
 bl outer
 nop
 li 0,1
 sc
.type f,@function
f:
 addis 2,12,(.TOC.-f)@ha
 addi 2,2,(.TOC.-f)@l
.localentry f,8
 ld 3,.Lx@toc(2)
 blr
.section .toc,"aw"
.Lx: .quad 42
"#,
        &["-target", "powerpc64le-linux-gnu"],
    );
    // A TOC call has no obligation to put the global entry address in r12.
    let script = write_fixture(t.path("aliases.ld"), "inner = f; outer = inner;\n");
    let image = t.path("image");
    bald_ok(&image, &["-flavor", "ld.bfd", "-pie", "--no-dynamic-linker"], &[&object, &script]);
    let call = sym_addr(&image, "_start") + 12;
    let word = u32::from_le_bytes(read_at_va(&image, call, 4).try_into().unwrap());
    assert_eq!(word & 0xfc00_0003, 0x4800_0001);
    assert_eq!(call + u64::from(word & 0x03ff_fffc), sym_addr(&image, "f") + 8);
}
