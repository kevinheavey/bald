#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, run};
use bald_test_support_elf::elf_script::section_table;
use bald_test_support_host_tools::skip_unless;
use std::collections::HashMap;

const COUNT: usize = 9_000;
const LIVE: [usize; 3] = [250, 252, COUNT - 1];

fn value(i: usize, second: bool) -> usize {
    (i * 17 + usize::from(second)) % 251
}

#[test]
fn overflow_name_ordinals_survive_gc_holes_and_reversed_file_order() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    let mut t = TestDir::new();
    for second in [false, true] {
        let prefix = if second { "b" } else { "a" };
        let mut source = String::new();
        if !second {
            source.push_str(".text\n.globl _start\n_start:\n call warnuser\n xor %edi,%edi\n");
            for i in LIVE {
                for p in ["a", "b"] {
                    source.push_str(&format!("movzbl {p}{i}(%rip),%eax\nadd %eax,%edi\n"));
                }
            }
            source.push_str("mov $60,%eax\nsyscall\n");
            source.push_str(".section .gnu.warning.a252,\"\",@progbits\n.ascii \"ordinal warning\"\n");
        } else {
            // Warnings apply to a symbol referenced from another input file.
            source.push_str(".text\n.globl warnuser\nwarnuser:\nlea a252(%rip),%rax\nret\n");
        }
        for n in 0..COUNT {
            let i = if second { COUNT - n - 1 } else { n };
            source.push_str(&format!(
                ".section .named.{i},\"a\",@progbits\n.p2align {}\n.globl {prefix}{i}\n{prefix}{i}: .quad {}\n",
                (i + usize::from(second)) % 5,
                value(i, second),
            ));
        }
        t.compile(&format!("{prefix}.s"), &source, &[]);
    }
    for gc in [false, true] {
        let mut serial_bytes = None;
        for threads in ["1", "4"] {
            let thread_option = format!("--threads={threads}");
            let mut flags = vec!["-static", "-e", "_start", &thread_option];
            if gc {
                flags.push("--gc-sections");
            }
            let (out, result) = t.link(&flags);
            assert!(result.status.success(), "{:?}", result);
            assert!(String::from_utf8_lossy(&result.stderr).contains("ordinal warning"));
            let expected = LIVE.into_iter().map(|i| value(i, false) + value(i, true)).sum::<usize>() % 256;
            assert_eq!(run(&out).status.code(), Some(expected as i32));
            let sections: HashMap<String, (u64, u64)> = section_table(&out)
                .into_iter()
                .filter(|(name, _, _)| name.starts_with(".named."))
                .map(|(name, addr, size)| (name, (addr, size)))
                .collect();
            assert_eq!(sections.len(), if gc { LIVE.len() } else { COUNT });
            for i in if gc { LIVE.to_vec() } else { (0..COUNT).collect() } {
                let (addr, size) = sections[&format!(".named.{i}")];
                let first_align = 1u64 << (i % 5);
                let second_align = 1u64 << ((i + 1) % 5);
                assert_eq!(addr % first_align.max(second_align), 0);
                assert_eq!(size, if second_align > 8 { 24 } else { 16 });
            }
            let bytes = std::fs::read(out).unwrap();
            if let Some(previous) = &serial_bytes {
                assert_eq!(&bytes, previous);
            }
            serial_bytes = Some(bytes);
        }
    }
}

#[test]
fn packing_boundary_preserves_warning_only_annotations() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    // Three ordinary names plus 248/249 custom names cover the 251-name
    // boundary. Repeated .text.* inputs force parallel binning for both files.
    for count in [248, 249] {
        let mut t = TestDir::new();
        let mut source = format!(
            ".text\n.globl _start\n_start:\ncall oldfunc\n\
             movzbl v{}(%rip),%edi\nmov $60,%eax\nsyscall\n",
            count - 1,
        );
        for i in 0..8_192 {
            source.push_str(&format!(".section .text.pad{i},\"ax\",@progbits\n.byte 0\n"));
        }
        for i in 0..count {
            source.push_str(&format!(".section .named.{i},\"a\",@progbits\nv{i}: .byte {}\n", i % 251,));
        }
        t.compile("boundary.s", &source, &[]);
        t.compile(
            "warning.s",
            ".text\n.globl oldfunc\noldfunc:ret\n\
             .section .gnu.warning.oldfunc,\"\",@progbits\n.ascii \"annotation warning\"\n",
            &[],
        );
        for gc in [false, true] {
            let mut serial = None;
            for threads in ["--threads=1", "--threads=4"] {
                let mut flags = vec!["-static", "-e", "_start", threads];
                if gc {
                    flags.push("--gc-sections");
                }
                let (out, result) = t.link(&flags);
                assert!(result.status.success(), "{:?}", result);
                assert!(String::from_utf8_lossy(&result.stderr).contains("annotation warning"));
                assert_eq!(run(&out).status.code(), Some(((count - 1) % 251) as i32));
                let named = section_table(&out).into_iter().filter(|(name, _, _)| name.starts_with(".named.")).count();
                assert_eq!(named, if gc { 1 } else { count });
                let bytes = std::fs::read(out).unwrap();
                if let Some(previous) = &serial {
                    assert_eq!(&bytes, previous);
                }
                serial = Some(bytes);
            }
        }
    }
}
