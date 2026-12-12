//! Unwind labels retain byte offsets and section-relative loader semantics.
#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, run};
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_lld::{Flavor, reference_lld};
use std::process::Command;

#[test]
fn labels_inside_surviving_unwind_records_keep_their_byte_offsets() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host(), "skipping: x86-64 ELF compiler required");
    // CIE version/augmentation at byte 8; the FDE's address range at byte 36.
    for (offset, expected) in [(8, 0x00527a01), (36, 18)] {
        for binding in ["global", "local"] {
            let mut t = TestDir::new();
            let object = t.add_source(
                "unwind.s",
                &format!(
                    ".text\n.globl _start\n_start:\n.cfi_startproc\n\
                 mov record(%rip),%eax\nsub ${expected},%eax\n\
                 mov %eax,%edi\nmov $60,%eax\nsyscall\n.cfi_endproc\n\
                 .section .eh_frame,\"a\",@progbits\n\
                 .{binding} record\n.set record, .eh_frame+{offset}\n"
                ),
            );
            for (reference, threads) in [(true, 1), (false, 1), (false, 4)] {
                let image = t.path("out");
                let mut command = if reference {
                    reference_lld(Flavor::LdLld)
                } else {
                    let mut command = bald_ld();
                    command.args(["--no-fork", &format!("--threads={threads}")]);
                    command
                };
                command.env("BALD_CACHE", "0").input_output(&object, &image).checked_as("link interior unwind label");
                assert_eq!(run(&image).status.code(), Some(0), "{binding}/{reference}");
            }
        }
    }
}

#[test]
fn shared_unwind_exports_are_rebased_by_the_loader() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.add_source(
        "library.s",
        ".text\n.globl f\nf:\n.cfi_startproc\nret\n.cfi_endproc\n\
         .section .eh_frame,\"a\",@progbits\n\
         .globl eh_start,eh_version\n\
         .set eh_start, .eh_frame\n.set eh_version, .eh_frame+8\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let consumer = t.path("consumer");
    let source = t.write(
        "consumer.c",
        r#"#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <string.h>
int main(int argc, char **argv) {
    (void)argc;
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) return 1;
    const unsigned char *start = dlsym(h, "eh_start");
    const unsigned char *version = dlsym(h, "eh_version");
    Dl_info info;
    if (!start || !version || !dladdr(start, &info)) return 2;
    if (version != start + 8) return 3;
    if (memcmp(version, "\1zR", 3)) return 4;
    return dlclose(h) != 0;
}
"#,
    );
    Command::new("cc").arg(&source).args(["-ldl", "-o"]).arg(&consumer).checked_as("compile dlopen consumer");
    for (reference, threads) in [(true, 1), (false, 1), (false, 4)] {
        let library = t.path("library.so");
        let mut command = if reference {
            reference_lld(Flavor::LdLld)
        } else {
            let mut command = bald_ld();
            command.args(["--no-fork", &format!("--threads={threads}")]);
            command
        };
        command
            .env("BALD_CACHE", "0")
            .args(["-shared", "--hash-style=both"])
            .input_output(&object, &library)
            .checked_as("link unwind exports");
        Command::new(&consumer).arg(&library).checked_as("load unwind exports");
        let dynamic = readelf_stdout(&["--dyn-syms", "-W"], &library);
        for name in ["eh_start", "eh_version"] {
            let row = dynamic.lines().find(|row| row.ends_with(name)).unwrap();
            assert!(!row.contains(" ABS ") && !row.contains(" UND "), "{row}");
        }
        assert_eq!(sym_addr(&library, "eh_version"), sym_addr(&library, "eh_start") + 8);
    }
}
