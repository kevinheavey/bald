//! GNU PIE local TLS relaxations, hidden function binding and loader scope.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod hosted;

use bald_validate::{Error, validate_invocation};

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn local_dynamic_and_general_dynamic_references_in_an_executable() {
    let source = r#"
__thread volatile int first = 5;
static __thread volatile int second = 7;

extern int read_hidden(void);
__asm__(".pushsection .text.read_hidden,\"ax\",@progbits\n"
        ".globl read_hidden\n"
        ".hidden read_hidden\n"
        ".type read_hidden,@function\n"
        "read_hidden: mov $11,%eax; ret\n"
        ".size read_hidden,.-read_hidden\n"
        ".popsection\n");
int main(void) {
    return first + second + read_hidden() - 23;
}
"#;
    let saved = hosted::link("gcc", "bfd", source, &["-fPIC", "-pie", "-Wl,--build-id=0x1234abcd"], b"");
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let reject = |at: u64, message: &str| {
        let mut bad = saved.image.clone();
        bad[at as usize] ^= 1;
        let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(message)), "{err}");
    };
    let (row, hidden) = out.symbols.iter().enumerate().find(|(_, s)| s.name == b"read_hidden").unwrap();
    assert_eq!((hidden.bind, hidden.vis), (0, 0));
    reject(section(b".symtab").offset + 24 * row as u64 + 16, "wrong output definition");

    let strings = section(b".dynstr").data;
    let symtab = section(b".dynsym");
    let row = symtab
        .data
        .as_chunks::<24>()
        .0
        .iter()
        .position(|row| {
            let name = u32::from_le_bytes(row[..4].try_into().unwrap()) as usize;
            strings[name..].starts_with(b"__tls_get_addr\0")
        })
        .unwrap();
    reject(symtab.offset + 24 * row as u64 + 4, "wrong client symbol metadata");

    let main = out.symbols.iter().find(|s| s.name == b"main").unwrap();
    let text = out.sections[main.section];
    let start = text.offset + main.value - text.addr;
    let bytes = &saved.image[start as usize..(start + main.size) as usize];
    let immediate = |prefix: &[u8]| {
        let pos = bytes.windows(prefix.len()).position(|w| w == prefix).unwrap();
        start + (pos + prefix.len()) as u64
    };
    // The global reference carries the TP-relative displacement. The
    // local dynamic sequence subtracts a separately checked module bias.
    reject(immediate(&[0x64, 0x48, 0x8b, 4, 0x25, 0, 0, 0, 0, 0x48, 0x81, 0xc0]), "TLS rewrite");
    reject(immediate(&[0x31, 0xc0, 0x64, 0x48, 0x8b, 0, 0x48, 0x2d]), "TLSLD rewrite");
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn executable_initial_exec_load_becomes_a_signed_thread_displacement() {
    let source = r#"
__thread volatile int value = 5;
extern int read_value(void);
__asm__(".pushsection .text.read_value,\"ax\",@progbits\n"
        ".globl read_value\n"
        ".type read_value,@function\n"
        "read_value: mov value@GOTTPOFF(%rip),%rax; mov %fs:(%rax),%eax; ret\n"
        ".size read_value,.-read_value\n"
        ".popsection\n");
int main(void) {
    return read_value() - 5;
}
"#;
    let saved = hosted::link("gcc", "bfd", source, &["-fPIE", "-pie", "-Wl,--build-id=0x1234abcd"], b"");
    validate_invocation(&saved.invocation, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let reader = out.symbols.iter().find(|s| s.name == b"read_value").unwrap();
    let section = out.sections[reader.section];
    let start = (section.offset + reader.value - section.addr) as usize;
    assert_eq!(&saved.image[start..start + 3], &[0x48, 0xc7, 0xc0]);
    for byte in [1, 2, 3, 6] {
        let mut bad = saved.image.clone();
        bad[start + byte] ^= 1;
        assert!(matches!(validate_invocation(&saved.invocation, &bad), Err(Error::Contradiction(_))));
    }
}

#[test]
#[ignore = "requires GCC, glibc, Bald and the link_snapshot example"]
fn incremental_client_accounts_for_local_got_and_unwind_reserves() {
    let source = r#"
#include <stdio.h>
#include <stdint.h>
__attribute__((visibility("hidden"))) int local_data = 7;
int *const saved[] = {&local_data, &local_data, &local_data};
int main(int argc, char **argv) {
    uintptr_t n = (uintptr_t)saved[argc % 3];
    __asm__ volatile ("subq local_data@GOTPCREL(%%rip), %0": "+r"(n)::"cc");
    puts("Here");
    return n != 0;
}
"#;
    let flags =
        ["-fPIE", "-pie", "-Wl,--incremental", "-Wl,--gc-sections,-z,now,-z,relro,--strip-debug,--build-id=0x1234abcd"];
    let saved = hosted::link("gcc", "bfd", source, &flags, b"Here\n");
    let cmd = &saved.invocation;
    assert!(cmd.incremental_client());
    validate_invocation(cmd, &saved.image).unwrap();
    let out = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| out.sections.iter().find(|s| s.name == name).unwrap();
    let got = section(b".got");
    let local = out.symbols.iter().find(|s| s.name == b"local_data").unwrap();
    let slot = got.data.as_chunks::<8>().0.iter().position(|v| *v == local.value.to_le_bytes()).unwrap();
    assert!(got.size > 16384 && section(b".data.rel.ro").size >= 24);
    let reject = |offset: u64, reason: &str| {
        let mut bad = saved.image.clone();
        bad[offset as usize] ^= 1;
        let err = validate_invocation(cmd, &bad).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(reason)), "{err}");
    };
    for name in [b".eh_frame".as_slice(), b".eh_frame_hdr", b".rela.dyn"] {
        let table = section(name);
        reject(table.offset + table.size, "invalid incremental spare");
    }
    reject(got.offset + got.size - 1, "incremental GOT spare");
    reject(got.offset + (slot * 8) as u64, "");
}
