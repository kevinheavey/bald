#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_elf_types::STT_FILE;
use bald_elf64_view::{Elf64View, SymbolTable};
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, output_ok, run};
use bald_test_support_drivers::CheckedCommand;
use std::process::Command;

#[test]
fn zero_discarded_and_split_local_values_are_initialized() {
    let mut t = TestDir::new();
    let mut source = String::from(
        r#"
.section .text.start,"ax",@progbits
.globl _start
_start:
 cmpq $17,probes(%rip)
 jne .Lfail
 mov probes+8(%rip),%rax
 cmpl $32768,(%rax)
 jne .Lfail
 mov probes+16(%rip),%rax
 cmpl $65535,(%rax)
 jne .Lfail
 xor %edi,%edi
 jmp .Lexit
.Lfail: mov $1,%edi
.Lexit: mov $60,%eax
 syscall
.section .data.live,"aw",@progbits
.globl probes
probes: .quad 0,dense_32768,dense_65535
# A relocation against the undefined null local must use value zero.
.reloc probes,R_X86_64_64,17
"#,
    );
    // Cross the production 2 * SYMBOL_CHUNK boundary, including a null local
    // and the section symbols; threads=1 and threads=4 exercise both loops.
    for i in 0..65_536 {
        source.push_str(&format!(".local dense_{i}\n.type dense_{i},@object\ndense_{i}: .long {i}\n"));
    }
    source.push_str(
        r#"
.section .data.dead,"aw",@progbits
dead_local: .quad 42
.section .debug_info,"",@progbits
.quad dead_local
.section .note.GNU-stack,"",@progbits
"#,
    );
    let object = t.object("locals.s", &source);
    // Emitted relocations also need the origin index of every retained
    // local, including runs that reserved space for their remaining names.
    for (discard, emit_relocs) in [(false, false), (true, false), (false, true)] {
        let mut serial = None;
        for threads in ["1", "4"] {
            let output = t.path(&format!("out-{threads}-{discard}-{emit_relocs}"));
            let mut command = Command::new(bald_bfd_executable());
            command
                .args(["--no-fork", "--gc-sections", "--build-id=none", "-e", "_start"])
                .arg(format!("--threads={threads}"))
                .env("BALD_CACHE", "0")
                .input_output(&object, &output);
            if discard {
                command.arg("--discard-all");
            }
            if emit_relocs {
                command.arg("--emit-relocs");
            }
            output_ok(&mut command, "link initialized local values");
            assert_eq!(run(&output).status.code(), Some(0), "{threads}, {discard}");
            let bytes = std::fs::read(&output).unwrap();
            let view = Elf64View::parse(&bytes).unwrap();
            let debug = view.sections().find(|&section| view.section_name(section) == Some(b".debug_info")).unwrap();
            let range = debug.file_range(bytes.len()).unwrap();
            assert_eq!(&bytes[range], &[0; 8], "discarded local tombstone");
            if !discard {
                // No input FILE. GNU mode must put the object name before
                // the first retained run, even with a filtered final run.
                let section = |name: &[u8]| view.sections().find(|&s| view.section_name_eq(s, name)).unwrap();
                let table = SymbolTable::parse(&bytes, section(b".symtab")).unwrap();
                let file = table.symbols().nth(1).unwrap();
                assert_eq!(file.info() & 15, STT_FILE);
                let names = &bytes[section(b".strtab").file_range(bytes.len()).unwrap()];
                assert!(names[file.name_offset() as usize..].starts_with(b"locals.o\0"));
            }
            if let Some(reference) = &serial {
                assert!(
                    reference == &bytes,
                    "local symbols changed with worker count, discard={discard}, emit_relocs={emit_relocs}"
                );
            } else {
                serial = Some(bytes);
            }
        }
    }
}

#[test]
fn split_global_values_follow_the_local_prefix_and_include_the_short_tail() {
    // Two full runs after the local prefix. The tail has both a TLS
    // definition and an unresolved weak reference.
    let mut t = TestDir::new();
    let object = t.object(
        "globals.s",
        r#"
.file "globals.s"
.section .data.live,"aw",@progbits
prefix: .quad 17
.altmacro
.macro global n
.globl dense_\n
dense_\n: .long \n
.endm
.set n,0
.rept 65536
global %n
.set n,n+1
.endr
.noaltmacro
.section .tdata,"awT",@progbits
.balign 8
.quad 0
.globl tls_tail
tls_tail: .quad 42
.weak absent
.text
.globl _start
_start:
 mov $1,%edi
 cmpq $17,prefix(%rip)
 jne .Lexit
 cmpl $32767,dense_32767(%rip)
 jne .Lexit
 cmpl $32768,dense_32768(%rip)
 jne .Lexit
 cmpl $65535,dense_65535(%rip)
 jne .Lexit
 mov $tls_tail@tpoff,%rax
 cmp $-8,%rax
 jne .Lexit
 mov $absent,%eax
 test %eax,%eax
 jne .Lexit
 xor %edi,%edi
.Lexit:
 mov $60,%eax
 syscall
.section .note.GNU-stack,"",@progbits
"#,
    );
    let link = |threads| {
        let output = t.path(&format!("globals-{threads}"));
        let mut command = Command::new(bald_bfd_executable());
        command
            .args(["--no-fork", "--no-incremental", "--gc-sections", "--build-id=none", "-e", "_start"])
            .arg(format!("--threads={threads}"))
            .env("BALD_CACHE", "0")
            .input_output(&object, &output);
        output_ok(&mut command, "link initialized global values");
        assert_eq!(run(&output).status.code(), Some(0), "threads={threads}");
        std::fs::read(output).unwrap()
    };
    assert!(link(1) == link(4), "global symbol values changed with worker count");
}
