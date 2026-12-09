#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_incremental::{checked, compile_asm};
use std::process::Command;

const IBT: &str =
    ".section .note.gnu.property,\"a\"\n.p2align 3\n.long 4,16,5\n.asciz \"GNU\"\n.long 0xc0000002,4,3\n.p2align 3\n";

#[test]
fn deferred_scalar_routes_require_the_invocations_binding_proof() {
    for rewrite in [false, true] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        compile_asm(
            dir,
            "x86_64-linux-gnu",
            "entry",
            &format!(
                ".text\n.globl entry\n.type entry,@function\nentry: endbr64\ncall *pointer(%rip)\nmov %eax,%edi\nmov $60,%eax\nsyscall\n{IBT}"
            ),
        );
        compile_asm(
            dir,
            "x86_64-linux-gnu",
            "targets",
            &format!(
                ".text\n.globl first,second\n.hidden first,second\n.type first,@function\n.type second,@function\nfirst: endbr64\nmov $11,%eax\nret\nsecond: endbr64\nmov $19,%eax\nret\n{IBT}"
            ),
        );
        let link = |cold| {
            let mut command = Command::new(bald_test_support_base::bald_bfd_executable());
            command.current_dir(dir).env("BALD_CACHE", if cold { "0" } else { "cache" });
            if rewrite {
                command.args(["-z", "rewrite-endbr"]);
            }
            checked(command.args([
                "--no-fork",
                "--threads=1",
                "--incremental",
                "--stats",
                "--build-id=none",
                "-e",
                "entry",
                "entry.o",
                "targets.o",
                "pointer.o",
                "-o",
                if cold { "fresh" } else { "out" },
            ]))
        };
        for (step, target, exit) in [(0, "first", 11), (1, "second", 19), (2, "first", 11)] {
            compile_asm(
                dir,
                "x86_64-linux-gnu",
                "pointer",
                &format!(
                    ".globl first,second\n.data\n.globl pointer\npointer: .quad {target}\n\
                     .quad {target}-.\n.long {target}\n.long {target}-.\n\
                     .reloc .,R_X86_64_32S,{target}-0x1000000\n.long 0\n\
                     .reloc .,R_X86_64_PLT32,{target}-4\n.long 0\n\
                     .fill 32,1,0\n.fill 4096,1,7\n{IBT}"
                ),
            );
            let log = link(false);
            if step != 0 {
                if rewrite {
                    assert!(log.contains("patch-link"), "{log}");
                } else {
                    assert!(
                        log.contains("fast relink declined: proof: changed inputs are not safely patchable"),
                        "{log}"
                    );
                    assert!(!log.contains("patch-link"), "{log}");
                }
            }
            assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(exit));
            let bytes = bald_test_support_incremental::read_output(dir.join("out")).unwrap();
            link(true);
            assert_eq!(bytes, std::fs::read(dir.join("fresh")).unwrap());
            assert!(link(false).contains("null-link"));
        }
    }
}

#[test]
fn pie_retargets_repair_explicit_and_packed_loader_addends() {
    use bald_elf64_view::Elf64View;

    let interpreter = "/lib64/ld-linux-x86-64.so.2";
    let can_execute = std::path::Path::new(interpreter).exists();

    for packed in [false, true] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        compile_asm(
            dir,
            "x86_64-linux-gnu",
            "entry",
            &format!(
                ".text\n.globl entry\nentry: endbr64\ncall *aligned(%rip)\nmov %eax,%ebx\ncall *odd(%rip)\n\
                 lea (%rax,%rbx,2),%edi\nmov $60,%eax\nsyscall\n\
                 .globl first,second\n.hidden first,second\n.type first,@function\n.type second,@function\n\
                 first: endbr64\nmov $11,%eax\nret\nsecond: endbr64\nmov $19,%eax\nret\n\
                 .data\n.p2align 3\n.byte 0\n.quad first,second\n{IBT}"
            ),
        );
        let link = |cold| {
            let mut cmd = Command::new(bald_test_support_base::bald_bfd_executable());
            cmd.current_dir(dir).env("BALD_CACHE", if cold { "0" } else { "cache" });
            if packed {
                cmd.args(["-z", "pack-relative-relocs"]);
            }
            checked(cmd.args([
                "-pie",
                "--dynamic-linker",
                interpreter,
                "-z",
                "rewrite-endbr",
                "--incremental",
                "--no-fork",
                "--threads=1",
                "--stats",
                "--build-id=none",
                "-e",
                "entry",
                "entry.o",
                "pointers.o",
                "-o",
                if cold { "fresh" } else { "out" },
            ]))
        };
        // entry.o contributes two odd-address RELA rows before pointers.o. The
        // latter's run starts past both, even when its aligned pointer moves to RELR.
        for (step, (aligned, odd, exit)) in
            [("first", "second", 41), ("second", "second", 57), ("second", "first", 49), ("first", "second", 41)]
                .into_iter()
                .enumerate()
        {
            compile_asm(
                dir,
                "x86_64-linux-gnu",
                "pointers",
                &format!(
                    ".globl first,second\n.data\n.p2align 3\n.globl aligned,odd\naligned: .quad {aligned}\n\
                 .byte 0\nodd: .quad {odd}\n.fill 4096,1,7\n{IBT}"
                ),
            );
            let log = link(false);
            if step != 0 {
                assert!(log.contains("patch-link"), "step={step}, packed={packed}: {log}");
            }
            let bytes = bald_test_support_incremental::read_output(dir.join("out")).unwrap();
            let view = Elf64View::parse(&bytes).unwrap();
            let size = |name| view.sections().find(|&s| view.section_name_eq(s, name)).map_or(0, |s| s.size());
            assert_eq!(size(b".rela.dyn"), if packed { 72 } else { 96 });
            assert_eq!(size(b".relr.dyn"), if packed { 8 } else { 0 });
            if can_execute {
                assert_eq!(
                    Command::new(dir.join("out")).status().unwrap().code(),
                    Some(exit),
                    "step={step}, packed={packed}"
                );
            }
            link(true);
            assert_eq!(bytes, std::fs::read(dir.join("fresh")).unwrap());
            assert!(link(false).contains("null-link"));
        }
    }
}
