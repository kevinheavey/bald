//! An -N/-n image still starts its TLS block at the block's strictest
//! alignment when that comes from a later TLS section: the thread pointer
//! offsets assume it. ld.lld leaves the block unaligned there, and programs
//! then read the wrong variables; both bald modes align it.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn magic_images_align_the_tls_block_to_its_strictest_section() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    let object = t.obj(
        "tls",
        ".text\n.globl _start\n_start: ret\n\
         .section .tdata,\"awT\",@progbits\n.byte 5\n\
         .section .tbss,\"awT\",@nobits\n.p2align 12\n.zero 16\n",
    );
    for flavor in ["ld.lld", "ld.bfd"] {
        for magic in ["-N", "-n"] {
            t.link_ok(&t.bald(flavor), &["-static", magic, &object]);
            let headers = t.readelf("-lW");
            let row = headers.lines().find(|line| line.trim_start().starts_with("TLS")).expect(&headers);
            let address = row.split_whitespace().nth(2).unwrap();
            let address = u64::from_str_radix(address.trim_start_matches("0x"), 16).unwrap();
            assert_eq!(address % 4096, 0, "{flavor} {magic}: {headers}");
        }
    }
}
