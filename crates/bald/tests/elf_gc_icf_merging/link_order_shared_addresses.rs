//! SHF_LINK_ORDER records go by the addresses of what they describe, also
//! where output sections share addresses.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use std::process::Command;

/// `.tbss` has the address of `.init_array`, and `.foo` and `.bar` both have address 0.
/// GNU ld 2.42 gives the same bytes.
#[test]
fn gnu_link_order_records_follow_shared_addresses() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "shared.s",
        ".globl _start\n.text\n_start: ret\n\
         .section .tbss.a,\"awT\",@nobits\n.zero 8\n\
         .section .tbss.b,\"awT\",@nobits\n.Lt: .zero 8\n\
         .section .init_array,\"aw\",@init_array\n.Li: .quad 0\n\
         .section .loaded,\"ao\",@progbits,.Lt,unique,3\n.ascii \"TBSSatO8\"\n\
         .section .loaded,\"ao\",@progbits,.Li,unique,4\n.ascii \"INITatO0\"\n\
         .section .foo,\"\",@progbits,unique,1\n.quad 0\n\
         .section .foo,\"\",@progbits,unique,2\n.Lf: .quad 0\n\
         .section .bar,\"\",@progbits\n.Lb: .quad 0\n\
         .section .unloaded,\"ao\",@progbits,.Lf,unique,5\n.ascii \"FOOatOF8\"\n\
         .section .unloaded,\"ao\",@progbits,.Lb,unique,6\n.ascii \"BARatOF0\"\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let output = t.path("shared");
    Command::new(bald_as(t.dir.path(), "ld"))
        .args(["-static", "-o"])
        .arg(&output)
        .args(&t.objects)
        .checked_as("link records of sections that share addresses");
    let image = std::fs::read(&output).unwrap();
    for records in [b"INITatO0TBSSatO8", b"BARatOF0FOOatOF8"] {
        assert!(
            image.windows(records.len()).any(|bytes| bytes == records),
            "{} are out of order",
            String::from_utf8_lossy(records)
        );
    }
}
