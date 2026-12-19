#![cfg(target_os = "linux")]
//! TLS accesses relaxed to local-exec in an executable, byte for byte as
//! GNU ld 2.44 (and LLD 23) write them:
//! - local-dynamic: `leaq x@tlsld(%rip), %rdi` and the call of
//!   `__tls_get_addr` become one `mov %fs:0, %rax` padded by data16
//!   prefixes, for the PLT call and for the `-fno-plt` GOT call alike. Bald
//!   as ld.bfd wrote mold's `xor`/`mov %fs:(%rax)`/`sub $0` sequence.
//! - general-dynamic: `mov %fs:0, %rax` then `lea off(%rax), %rax`, where
//!   Bald wrote `add $off, %rax`.
use bald_test_support_base::elf_core::TestDir;
use std::process::Command;

fn start_bytes(t: &mut TestDir, flavor: &str) -> String {
    let exe = t.link_ok(&["-flavor", flavor, "-static"]);
    let dump = Command::new("objdump").args(["-d", "--disassemble=_start"]).arg(&exe).output().unwrap();
    let dump = String::from_utf8_lossy(&dump.stdout);
    let bytes: Vec<&str> =
        dump.lines().filter_map(|line| line.split('\t').nth(1)).flat_map(str::split_whitespace).collect();
    bytes.join(" ")
}

#[test]
fn local_dynamic_to_local_exec_writes_gnu_ld_bytes() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "t.s",
        ".text\n.globl _start\n_start:\n leaq x@tlsld(%rip), %rdi\n call __tls_get_addr@PLT\n \
         leaq x@dtpoff(%rax), %rax\n leaq x@tlsld(%rip), %rdi\n call *__tls_get_addr@GOTPCREL(%rip)\n \
         leaq x@dtpoff(%rax), %rax\n ret\n.globl __tls_get_addr\n__tls_get_addr: ret\n\
         .section .tbss,\"awT\",@nobits\nx: .zero 8\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let lea = "48 8d 80 f8 ff ff ff";
    let expected = format!("66 66 66 64 48 8b 04 25 00 00 00 00 {lea} 66 66 66 66 64 48 8b 04 25 00 00 00 00 {lea} c3");
    assert_eq!(start_bytes(&mut t, "ld.bfd"), expected);
}

#[test]
fn general_dynamic_to_local_exec_adds_the_offset_with_lea() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "t.s",
        ".text\n.globl _start\n_start:\n .byte 0x66\n leaq x@tlsgd(%rip), %rdi\n .word 0x6666\n \
         rex64 call __tls_get_addr@PLT\n ret\n.globl __tls_get_addr\n__tls_get_addr: ret\n\
         .section .tbss,\"awT\",@nobits\nx: .zero 8\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        assert_eq!(start_bytes(&mut t, flavor), "64 48 8b 04 25 00 00 00 00 48 8d 80 f8 ff ff ff c3", "{flavor}");
    }
}
