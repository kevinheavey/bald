#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::CheckedCommand;
use std::process::Command;

#[test]
fn small_member_edges_keep_file_ids_across_pipeline_and_cache_paths() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("entry.s", ".text\n.globl _start\n_start: call member_0\nmov %eax,%edi\nmov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n");
    let mut members = Vec::new();
    for i in 0..32 {
        // Unselected members interleave the selected chain: loaded indices
        // must remain distinct from compacted live-file positions.
        if i % 3 == 0 {
            members.push(t.object(&format!("unused_{i}.s"), &format!(
                ".section .text.never_{i},\"ax\",@progbits\n.globl never_{i}\nnever_{i}: ret\n.section .note.GNU-stack,\"\",@progbits\n"
            )));
        }
        let body = if i == 31 { "call tail".into() } else { format!("call member_{}", i + 1) };
        let mut source = format!(
            ".section .text.live_{i},\"ax\",@progbits\n.globl member_{i}\nmember_{i}: .cfi_startproc\n{body}\nret\n.cfi_endproc\n\
             .section .text.dead_{i},\"ax\",@progbits\n.globl dead_{i}\ndead_{i}: ret\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        );
        // One selected member crosses the pipeline threshold. Its neighbors
        // are filled later, in live-file order rather than archive order.
        if i == 13 {
            source.push_str(".section .padding,\"\",@progbits\n.zero 4096\n");
        }
        let member = t.object(&format!("member_{i}.s"), &source);
        assert_eq!(std::fs::metadata(&member).unwrap().len() >= 4096, i == 13);
        members.push(member);
    }
    members.reverse();
    // Unselected bytes enable the large-archive pipeline without changing
    // the selected members' deliberately small parse work.
    members.push(t.object(
        "padding.s",
        ".section .padding,\"\",@progbits\n.zero 8388608\n.globl unused_padding\nunused_padding: .byte 0\n",
    ));
    let refs: Vec<_> = members.iter().map(|p| p.as_path()).collect();
    t.archive("members.a", &refs, "rcs");
    // The second eager object follows the whole archive. Its scan must
    // populate its own input slot, not the first member's slot.
    t.add_source(
        "tail.s",
        ".section .text.tail,\"ax\",@progbits\n.globl tail\ntail: jmp answer\n\
         .section .text.answer,\"ax\",@progbits\nanswer: mov $42,%eax\nret\n\
         .section .text.dead,\"ax\",@progbits\ndead_tail: ret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let lld = bald_as(t.dir.path(), "ld.lld");
    for (driver, linker) in [bald_bfd_executable(), lld].into_iter().enumerate() {
        for threads in ["--threads=1", "--threads=8"] {
            let cache_path = t.path(&format!("cache-{driver}-{threads}"));
            for cache in [std::path::Path::new("0"), &cache_path, &cache_path] {
                let image = t.path("image");
                Command::new(&linker)
                    .env("BALD_CACHE", cache)
                    .args(["--no-fork", "--gc-sections", threads, "--build-id=uuid"])
                    .args(&t.objects)
                    .output_file(&image)
                    .checked_as("link small-member GC pipeline");
                assert_eq!(run(&image).status.code(), Some(42));
                let symbols = readelf_stdout(&["-sW"], &image);
                assert!(symbols.lines().any(|line| { line.split_whitespace().last() == Some("member_31") }));
                assert!(!symbols.lines().any(|line| {
                    line.split_whitespace()
                        .last()
                        .is_some_and(|name| name.starts_with("dead_") || name.starts_with("never_"))
                }));
            }
        }
    }
}
