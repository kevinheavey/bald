#![cfg(target_os = "linux")]
//! GNU ld binds TLS descriptors lazily through a GOT slot. The link finds that
//! slot by address, and debug sections all sit at address 0.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::have;

#[test]
fn a_lazy_descriptor_slot_leaves_large_debug_sections_alone() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && have(&["clang"]),
        "skipping: needs clang on an x86-64 Linux ELF host"
    );
    let t = AsmLinks::new();
    let object = t.obj(
        "descriptor",
        ".text\n.globl get\n.type get,@function\nget: leaq v@tlsdesc(%rip), %rax\ncall *v@tlscall(%rax)\nret\n\
         .section .tdata,\"awT\",@progbits\n.globl v\nv: .long 7\n\
         .section .debug_info,\"\",@progbits\n.fill 0x20000,1,0x5a\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        for threads in ["--threads=1", "--threads=4"] {
            let flags = ["-shared", "-z", "lazy", "--no-incremental", threads, &object];
            t.link_to_ok(&t.bald(flavor), "out.so", &flags, false);
            let image = Image::read(&t.path("out.so"));
            let info = image.contents(image.expect(".debug_info"));
            assert_eq!(info.len(), 0x20000, "{flavor} {threads}");
            assert_eq!(info.iter().position(|&byte| byte != 0x5a), None, "{flavor} {threads}");
        }
    }
}
