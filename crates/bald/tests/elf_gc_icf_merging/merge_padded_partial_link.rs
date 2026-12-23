#![cfg(target_os = "linux")]
//! `-r` pads each input's constants to their alignment. Constants whose size
//! the alignment does not divide then no longer start at multiples of it.
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_base::elf_tools::bald_ok;
use std::path::Path;

/// Four inputs of three 12-byte constants aligned to 8 are padded to 40 bytes
/// each, and the last one ends at 156, a multiple of 12. Merging 12 bytes at a
/// time cut the second and third inputs' constants in the middle.
#[test]
fn constants_padded_by_a_partial_link_keep_their_values() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let mut check = String::from(".globl _start\n_start:\n");
    let mut objects = Vec::new();
    for file in 1..=4 {
        let mut source = format!(".globl t{file}\n.section .rodata.cst12,\"aM\",@progbits,12\n.balign 8\nt{file}:\n");
        for entry in 0..3 {
            let first = file * 100 + entry * 10;
            source += &format!(".long {}, {}, {}\n", first, first + 1, first + 2);
            for word in 0..3 {
                check += &format!("cmpl ${}, t{file}+{}(%rip)\njne 1f\n", first + word, entry * 12 + word * 4);
            }
        }
        objects.push(t.object(&format!("c{file}.s"), &source));
    }
    check += "xorl %edi, %edi\njmp 2f\n1: movl $1, %edi\n2: movl $60, %eax\nsyscall\n";
    let start = t.object("start.s", &check);
    let inputs: Vec<&Path> = objects.iter().map(|object| object.as_path()).collect();
    for personality in ["ld.bfd", "ld.lld"] {
        let (partial, image) = (t.path("partial.o"), t.path("image"));
        bald_ok(&partial, &["-flavor", personality, "-r"], &inputs);
        bald_ok(&image, &["-flavor", personality], &[&start, &partial]);
        assert_eq!(run(&image).status.code(), Some(0), "{personality}");
    }
}
