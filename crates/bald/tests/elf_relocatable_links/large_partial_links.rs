#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached};

/// Large partial links rewrite relocations and copy contents in parallel;
/// one worker does both in input order. GNU mode also drops the unwind
/// records of the second object's duplicate group.
#[test]
fn large_partial_links_are_the_same_with_one_worker_and_many() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let mut object = |name: &str, fill: u32| {
        let strings: String = (0..40)
            .map(|i| format!(".section .rodata.{name}{i}.str1.1,\"aMS\",@progbits,1\n.L{i}: .asciz \"{}\"\n", i % 7))
            .collect();
        let source = format!(
            ".section .text.shared,\"axG\",@progbits,shared,comdat\n.weak shared\n.type shared,@function\n\
             shared:\n.cfi_startproc\n.cfi_def_cfa_offset 16\nret\n.cfi_endproc\n\
             .section .text.{name},\"ax\",@progbits\n.globl {name}\n.type {name},@function\n\
             {name}:\n.cfi_startproc\ncall shared\nlea .L3(%rip), %rax\nret\n.cfi_endproc\nlocal_{name}: ret\n\
             {strings}.data\n.rept 40000\n.quad {name}, local_{name}, .L5\n.endr\n.fill 34000000,1,{fill}\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        );
        t.object(&format!("{name}.s"), &source)
    };
    let inputs = [object("first", 3), object("second", 5)];
    for personality in ["ld.lld", "ld.bfd"] {
        let link = |workers: &str| {
            let output = t.path(&format!("{personality}-{workers}.o"));
            uncached(bald_bfd_executable())
                .args(["-flavor", personality, "-r", &format!("--threads={workers}"), "-o"])
                .arg(&output)
                .args(&inputs)
                .checked_output();
            std::fs::read(output).unwrap()
        };
        let serial = link("1");
        assert!(serial.len() > 64 << 20);
        assert!(serial == link("8"), "{personality}");
    }
}
