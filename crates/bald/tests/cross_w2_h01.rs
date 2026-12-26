#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;

/// GAS emits both references to the global at offset zero with just their
/// addends in place. Only the section-symbol load is already resolved.
#[test]
fn sh4_branch_to_section_start_and_aligned_literal_through_partial_link() {
    let Some(t) = AsmLinks::with_tools(&["clang", "sh4-linux-gnu-as", "sh4-linux-gnu-objcopy"]) else { return };
    t.write(
        "a.s",
        ".text
         .global dest, _start
         dest: .long 0
         _start: mov.l dest+1020,r4
         mov.l .Lpool,r5
         .space 244
         bt dest
         .space 766
         .Lpool: .long 37
         ",
    );
    t.tool("sh4-linux-gnu-as", &["--relax", "a.s", "-o", "a.o"]);
    let ld = t.bald("ld.bfd");
    t.link_to_ok(&ld, "partial.o", &["-r", "a.o"], false);
    for input in ["a.o", "partial.o"] {
        t.link_to_ok(&ld, "out", &[input], false);
        t.tool("sh4-linux-gnu-objcopy", &["-O", "binary", "-j", ".text", "out", "text"]);
        let text = std::fs::read(t.path("text")).unwrap();
        // Both loads use the same aligned PC. The branch is at its negative limit.
        assert_eq!((text[5], text[7], text[253]), (0xd4, 0xd5, 0x89));
        let literal = |pc: usize| ((pc + 4) & !3) + 4 * usize::from(text[pc]);
        assert_eq!((literal(4), literal(6), 256 + 2 * i32::from(text[252] as i8)), (1020, 1020, 0), "{input}");
    }
}
