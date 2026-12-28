#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr};

#[test]
fn gnu_static_ppc64_can_use_the_last_word_of_one_toc() {
    let Some(t) = TestDir::requiring(&["clang", "llvm-nm"], "clang or llvm-nm is missing") else { return };
    let flags = &["-target", "powerpc64le-linux-gnu"];
    // The load after bl leaves no nop for a TOC switch to replace.
    let caller = clang_object(
        &t.path("caller.s"),
        r#"
.abiversion 2
.text
.globl _start
_start:
 addis 2,12,(.TOC.-_start)@ha
 addi 2,2,(.TOC.-_start)@l
.localentry _start,8
 bl f
 ld 4,.Lfirst@toc(2)
 add 3,3,4
 li 0,1
 sc
.section .toc,"aw"
.Lfirst: .quad 7
.space 32760
"#,
        flags,
    );
    let callee = clang_object(
        &t.path("callee.s"),
        r#"
.abiversion 2
.text
.globl f
.type f,@function
f:
 addis 2,12,(.TOC.-f)@ha
 addi 2,2,(.TOC.-f)@l
.localentry f,8
 ld 3,.Llast@toc(2)
 blr
.section .toc,"aw"
.space 32760
.Llast: .quad 35
"#,
        flags,
    );
    let image = t.path("image");
    bald_ok(&image, &["-flavor", "ld.bfd", "-static"], &[&caller, &callee]);
    let word = |addr| u32::from_le_bytes(read_at_va(&image, addr, 4).try_into().unwrap());
    let call = sym_addr(&image, "_start") + 8;
    let local = sym_addr(&image, "f") + 8;
    assert_eq!(u64::from(word(call)), 0x4800_0001 | (local - call));
    assert_eq!(word(local), 0xe862_7ff8); // ld 3,32760(2)
}
