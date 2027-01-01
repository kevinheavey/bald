#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_base::elf_tools::{read_at_va, sym_addr};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_incremental::cache;

#[test]
fn target_batches_keep_exact_identity_when_worker_count_changes() {
    let mut t = TestDir::new();
    let mut source = String::from(
        r#"
.text
.globl _start
_start:
 call f0
 cmp $42,%eax
 jne .Lfail
 call f4095
 cmp $43,%eax
 jne .Lfail
 xor %edi,%edi
 jmp .Lexit
.Lfail: mov $1,%edi
.Lexit: mov $60,%eax
 syscall
.section .text.a,"ax",@progbits
a: mov $42,%eax
 ret
.section .text.b,"ax",@progbits
b: mov $43,%eax
 ret
"#,
    );
    for i in 0..4096 {
        let callee = if i % 2 == 0 { "a" } else { "b" };
        source.push_str(&format!(
            ".section .text.f{i},\"ax\",@progbits\n.globl f{i}\nf{i}:\n\
             .cfi_startproc\ncall {callee}\nret\n.cfi_endproc\n"
        ));
    }
    source.push_str(".data\n.globl probes\nprobes:\n");
    for i in 0..4096 {
        source.push_str(&format!(".quad f{i}\n"));
    }
    source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    let object = t.object("batches.s", &source);
    let directory = object.parent().unwrap();
    let output = t.path("out");
    let mut golden = None;
    for (threads, cached) in [("1", true), ("4", true), ("4", false)] {
        if output.exists() {
            std::fs::remove_file(&output).unwrap();
        }
        bald_ld()
            .args(["--no-fork", "--icf=all", "--build-id=none", "--stats", "-e", "_start"])
            .arg(format!("--threads={threads}"))
            .env("BALD_CACHE", cache(directory, !cached))
            .input_output(&object, &output)
            .checked_as("link ICF target batches");
        assert_eq!(run(&output).status.code(), Some(0));
        let words = read_at_va(&output, sym_addr(&output, "probes"), 4096 * 8);
        let pointers: Vec<_> = words.as_chunks::<8>().0.iter().map(|word| u64::from_le_bytes(*word)).collect();
        assert_ne!(pointers[0], pointers[1]);
        for (index, &pointer) in pointers.iter().enumerate() {
            assert_eq!(pointer, pointers[index % 2], "candidate {index}");
        }
        let bytes = std::fs::read(&output).unwrap();
        match &golden {
            Some(golden) => assert_eq!(&bytes, golden),
            None => golden = Some(bytes),
        }
    }
}

#[test]
fn repeated_global_targets_keep_their_offsets_and_addends() {
    let mut t = TestDir::new();
    let object = t.object(
        "offsets.s",
        r#"
.data
.globl base,inner,refs
base: .byte 1,2,3
inner: .byte 4
refs: .quad a,b,c,d,e
.macro candidate name, target
.section .text.\name,"ax",@progbits
\name: .quad \target
.endm
candidate a, base
candidate b, inner
candidate c, inner
candidate d, base+3
candidate e, inner-3
.section .note.GNU-stack,"",@progbits
"#,
    );
    let output = t.path("out");
    for threads in ["1", "4"] {
        bald_ld()
            .args(["--no-fork", "--icf=all", "--build-id=none", "-e", "0"])
            .arg(format!("--threads={threads}"))
            .env("BALD_CACHE", cache(object.parent().unwrap(), true))
            .input_output(&object, &output)
            .checked_as("link ICF targets at zero and nonzero offsets");
        let bytes = read_at_va(&output, sym_addr(&output, "refs"), 5 * 8);
        let pointers: Vec<_> = bytes.as_chunks::<8>().0.iter().map(|word| u64::from_le_bytes(*word)).collect();
        assert_ne!(pointers[0], pointers[1]);
        assert_eq!(pointers[0], pointers[4]);
        assert_eq!(pointers[1], pointers[2]);
        assert_eq!(pointers[1], pointers[3]);
        for (i, sym) in ["base", "inner"].into_iter().enumerate() {
            assert_eq!(read_at_va(&output, pointers[i], 8), sym_addr(&output, sym).to_le_bytes());
        }
    }
}
