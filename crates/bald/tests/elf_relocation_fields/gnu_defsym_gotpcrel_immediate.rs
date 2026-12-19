#![cfg(target_os = "linux")]
//! A `--defsym` constant is an absolute symbol, as an object's `.set` one
//! is: GNU ld 2.44 relaxes a non-PIC GOTPCRELX load of it to `mov $imm`
//! when the value fits the sign-extended (or, for a 32-bit `mov`, the
//! zero-extended) immediate, and keeps the GOT load otherwise. Bald kept
//! the load for every `--defsym` value.
use bald_test_support_base::elf_core::{TestDir, run};
use std::process::Command;

#[test]
fn a_defsym_constant_got_load_becomes_an_immediate_as_in_gnu_ld() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "g.s",
        ".text\n.globl _start\n_start:\n  movabs $target, %rdx\n  mov target@GOTPCREL(%rip), %rax\n  \
         mov target@GOTPCREL(%rip), %ecx\n  xorl %edi, %edi\n  cmp %rdx, %rax\n  setne %dil\n  \
         movl $60, %eax\n  syscall\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    // (value, the 64-bit load's form, the 32-bit load's form), as GNU ld 2.44 writes them.
    let cases = [
        ("0x7fffffff", "mov    $0x7fffffff,%rax", "mov    $0x7fffffff,%ecx"),
        ("0xffffffff80000000", "mov    $0xffffffff80000000,%rax", "mov    (%rip)"),
        ("0xffffffff", "mov    (%rip)", "mov    $0xffffffff,%ecx"),
        ("0x100000000", "mov    (%rip)", "mov    (%rip)"),
    ];
    for (value, wide, narrow) in cases {
        let defsym = format!("--defsym=target={value}");
        let exe = t.link_ok(&["-flavor", "ld.bfd", "-static", &defsym]);
        assert_eq!(run(&exe).status.code(), Some(0), "{value}");
        let listing = Command::new("objdump").args(["-d", "--no-show-raw-insn"]).arg(&exe).output().unwrap();
        let listing = String::from_utf8_lossy(&listing.stdout);
        // A kept GOT load reads `mov 0x...(%rip),%reg`.
        let form = |line: &str| {
            let instruction = line.split('\t').nth(1).unwrap_or("").to_owned();
            if instruction.contains("(%rip)") { "mov    (%rip)".to_owned() } else { instruction }
        };
        let loads: Vec<String> = listing
            .lines()
            .filter(|line| line.contains("\tmov ") && (line.contains(",%rax") || line.contains(",%ecx")))
            .map(form)
            .collect();
        assert_eq!(loads, [wide, narrow], "{value}\n{listing}");
    }
}
