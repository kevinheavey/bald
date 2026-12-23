#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

// Minimal static startup. Apply the bounded IRELATIVE rows and call one
// winner directly and the other through a pointer initialized at link time.
const ENTRY: &str = r#"
.weak __rela_iplt_start, __rela_iplt_end
.globl _start
_start:
    lea __rela_iplt_start(%rip), %r12
    lea __rela_iplt_end(%rip), %r13
.Lnext:
    cmp %r13, %r12
    je .Lrun
    call *16(%r12)
    mov (%r12), %rdi
    mov %rax, (%rdi)
    add $24, %r12
    jmp .Lnext
.Lrun:
    call first
    mov %eax, %ebx
    call *ptr(%rip)
    lea (%rax,%rbx,2), %edi
    mov $60, %eax
    syscall
.data
.balign 8
ptr: .quad second, first
.section .note.GNU-stack,"",@progbits
"#;

fn resolver(name: &str, value: u8) -> String {
    format!(
        r#"
.globl {name}
.type {name}, @gnu_indirect_function
{name}:
    lea .Limplementation(%rip), %rax
    ret
.size {name},.-{name}
.Limplementation:
    mov ${value}, %eax
    ret
.section .note.GNU-stack,"",@progbits
"#
    )
}

#[test]
fn archive_winners_supply_both_runtime_resolvers_and_link_time_addresses() {
    // The .iplt/.igot layout is specific to Bald's static executable.
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    assemble(dir, "a.o", &resolver("first", 11));
    assemble(dir, "b.o", &resolver("second", 17));
    run(dir, Command::new("ar").args(["rcs", "lib.a", "b.o", "a.o"]));
    let archive = fs::read(dir.join("lib.a")).unwrap();
    for gc_sections in [false, true] {
        for stripped in [false, true] {
            let options = Options { gc_sections, stripped, ..Options::default() };
            let output = link(dir, &["entry.o", "lib.a"], gc_sections, stripped);
            let check = |bytes: &[u8]| validate(&options, &[&entry, &archive], bytes);
            let report = check(&output).unwrap();
            assert_eq!((report.fields, report.dynamic_fields), (6, 3));
            assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(39));

            let obj = parse(&output).unwrap();
            let at = |name: &[u8]| obj.sections.iter().find(|s| s.name == name).unwrap().offset as usize;
            let rela = at(b".rela.iplt");
            let got = at(b".igot");
            let plt = at(b".iplt");
            // Corrupt each edge separately, including a nonzero symbol
            // index and the last byte of the final instruction slot.
            for pos in [
                rela,
                rela + 8,
                rela + 12,
                rela + 16,
                rela + 24,
                rela + 48,
                rela + 64,
                got,
                plt,
                plt + 2,
                plt + 31,
                at(b".data"),
            ] {
                let mut bad = output.clone();
                bad[pos] ^= 1;
                assert!(matches!(check(&bad), Err(Error::Contradiction(_))), "{pos:#x}");
            }
            // Both slots still agree with their relocation addends,
            // but now invoke the other implementation's resolver.
            let mut swapped = output.clone();
            for i in 0..8 {
                swapped.swap(rela + 16 + i, rela + 40 + i);
                swapped.swap(got + i, got + 8 + i);
            }
            assert!(matches!(check(&swapped), Err(Error::Contradiction(_))));
            if !stripped {
                for name in [b"first".as_slice(), b"second", b"__rela_iplt_start", b"__rela_iplt_end"] {
                    let mut bad = output.clone();
                    let row = obj.symbols.iter().position(|s| s.name == name).unwrap();
                    bad[at(b".symtab") + row * 24 + 8] ^= 1;
                    assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
                }
            }
        }
    }
}

#[test]
fn inactive_resolver_does_not_authorize_an_iplt_slot() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let start = assemble(dir, "start.o", ".globl _start\n_start: ret\n");
    let inactive = assemble(dir, "unused.o", &resolver("unused", 0));
    let output = link(dir, &["start.o", "unused.o"], false, false);
    let options = Options::default();
    let report = validate(&options, &[&start, &inactive], &output).unwrap();
    assert_eq!(report.dynamic_fields, 0);
    let misplaced = ".data\n.globl unused\n.type unused,@gnu_indirect_function\nunused: .quad 0\n";
    let bad = assemble(dir, "bad.o", misplaced);
    assert!(matches!(validate(&options, &[&start, &bad], &output), Err(Error::Unsupported(_))));
}

#[test]
fn aliases_sharing_resolver_code_need_distinct_justified_entries() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let entry = ".globl _start\n_start: call first\ncall alias\nret\n";
    let both = assemble(dir, "calls.o", entry);
    let code = resolver("first", 11) + ".weak alias\n.set alias, first\n";
    let symbols = assemble(dir, "resolvers.o", &code);
    let options = Options::default();
    let mut output = link(dir, &["calls.o", "resolvers.o"], false, false);
    let report = validate(&options, &[&both, &symbols], &output).unwrap();
    assert_eq!(report.dynamic_fields, 2);

    // Re-target the second input and output call consistently. All fields
    // are correct but no live use now explains the second IRELATIVE slot.
    let one = assemble(dir, "one.o", &entry.replace("call alias", "call first"));
    let image = parse(&output).unwrap();
    let text = image.sections.iter().find(|s| s.name == b".text").unwrap().offset as usize;
    let first = i32::from_le_bytes(output[text + 1..text + 5].try_into().unwrap());
    output[text + 6..text + 10].copy_from_slice(&(first - 5).to_le_bytes());
    assert!(matches!(validate(&options, &[&one, &symbols], &output),
        Err(Error::Contradiction(reason)) if reason.contains("unexplained IPLT entries")));
}

#[test]
fn one_checked_resolver_can_choose_two_implementations_at_runtime() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // The caller pushes only the return address. The kernel's argc is
    // therefore the next stack word when our resolver runs.
    let source = r#"
.globl first
.type first,@gnu_indirect_function
first:
    lea .Lone(%rip), %rax
    lea .Ltwo(%rip), %rdx
    cmpq $1,8(%rsp)
    cmovne %rdx,%rax
    ret
.size first,.-first
.Lone: mov $5,%eax
    ret
.Ltwo: mov $9,%eax
    ret
.section .note.GNU-stack,"",@progbits
"#;
    let entry = assemble(dir, "entry.o", ENTRY);
    let code = assemble(dir, "code.o", source);
    let fixed = assemble(dir, "fixed.o", &resolver("second", 3));
    let image = link(dir, &["entry.o", "code.o", "fixed.o"], false, false);
    let check = |bytes: &[u8]| validate(&Options::default(), &[&entry, &code, &fixed], bytes);
    assert_eq!(check(&image).unwrap().dynamic_fields, 3);
    let mut cmd = Command::new(dir.join("out"));
    assert_eq!(cmd.status().unwrap().code(), Some(13));
    assert_eq!(cmd.arg("alternate").status().unwrap().code(), Some(21));
    let elf = parse(&image).unwrap();
    let records = elf.sections.iter().find(|s| s.name == b".rela.iplt").unwrap();
    let mut wrong = image.clone();
    wrong[records.offset as usize + 16] ^= 1;
    assert!(matches!(check(&wrong), Err(Error::Contradiction(_))));
}
