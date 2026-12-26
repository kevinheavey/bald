use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn i386_imported_gd_preserves_the_got_base_in_eax() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objcopy", "readelf"], false) else { return };
    let target = "i386-linux-gnu";
    t.obj_for("provider", target, &[], ".section .tdata,\"awT\",@progbits\n.globl x\nx: .long 99\n");
    t.obj_for(
        "caller",
        target,
        &[],
        ".text\n.globl _start\n_start: movl %ebx,%eax\nleal x@tlsgd(%eax),%eax\n\
         call ___tls_get_addr@PLT\nnop\nret\n",
    );
    for (driver, op, slot) in [("ld.bfd", 0x2b, "R_386_TLS_TPOFF32 "), ("ld.lld", 0x03, "R_386_TLS_TPOFF ")] {
        let linker = t.bald(driver);
        t.link_to_ok(&linker, "provider.so", &["-m", "elf_i386", "-shared", "provider.o"], false);
        t.link_ok(&linker, &["-m", "elf_i386", "-pie", "caller.o", "provider.so"]);
        let relocs = t.readelf("-rW");
        assert!(relocs.lines().any(|line| line.contains(slot) && line.ends_with(" x")), "{relocs}");
        let text = t.dump(".text");
        // xchg %eax,%ecx; addr16 mov %gs:0,%eax; sub/add disp32(%ecx),%eax
        assert_eq!(&text[2..10], &[0x91, 0x67, 0x65, 0xa1, 0, 0, op, 0x81], "{driver}");
        assert_eq!(text[14], 0xc3);
    }
}
