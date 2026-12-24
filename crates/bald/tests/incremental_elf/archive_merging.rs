#![cfg(not(windows))]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_elf::elf_cache::assert_verdict;
use bald_test_support_elf::elf_harness::link_image;
use bald_test_support_verdict::Verdict;

#[test]
fn retained_archive_closure_preserves_merge_order_and_suffix_folding() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", ".text\n.globl _start\n_start: call foo; mov %eax,%edi; mov $60,%eax; syscall\n", &[]);
    let mut source =
        String::from(".text\n.globl foo\nfoo: mov $42,%eax; ret\n.section .rodata.str1.1,\"aMSR\",@progbits,1\n");
    // Enough distinct shard destinations and suffixes to distinguish the
    // small and large merge scans even when all references remain correct.
    for i in 0..256 {
        source.push_str(&format!(".asciz \"prefix-{i}-suffix\"\n.asciz \"{i}-suffix\"\n"));
    }
    let member = t.obj("member.s", &source, &[]);
    // The parse pipeline is selected by lazy input bytes, including members
    // the closure leaves out; avoid a libc/toolchain-dependent large archive.
    let padding = t.obj("padding.s", ".section .padding,\"\"\n.globl padding\npadding: .space 8388608\n", &[]);
    t.archive("lib.a", &[&member, &padding], "rcs");
    let flags = ["--no-fork", "--stats", "--threads=8", "--gc-sections", "--icf=all"];
    let image = t.link_ok(&flags);
    assert_eq!(run(&image).status.code(), Some(42));
    for section in [".text.edit", ".text", ".text.edit"] {
        t.objects.remove(0);
        t.compile("entry.s", &format!(".section {section},\"ax\",@progbits\n.globl _start\n_start: call foo; mov %eax,%edi; mov $60,%eax; syscall\n"), &[]);
        let entry = t.objects.pop().unwrap();
        t.objects.insert(0, entry);
        let (image, output) = t.link(&flags);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(log.contains("archive-closure: reused 1 groups"), "{log}");
        assert_eq!(run(&image).status.code(), Some(42));
        assert!(std::fs::read(image).unwrap() == link_image(&t, "scratch", &flags, &[("BALD_CACHE", "0")]), "{log}");
        assert_verdict(&t.link(&flags).1, Verdict::Null);
    }
}

/// A link that takes over the retained closure builds no archive name table,
/// so the order of its symbols must not come from one. Enough definitions
/// for a sharded table, and more references than definitions, are what once
/// made a GNU mode link from scratch order them by that table.
#[test]
fn a_retained_archive_closure_keeps_the_symbol_order() {
    const MEMBERS: usize = 8;
    const NAMES: usize = 2100;
    let Some(mut t) = TestDir::x86_64() else { return };
    let members: Vec<_> = (0..MEMBERS)
        .map(|member| {
            let mut source = String::from(".text\n");
            for i in 0..NAMES {
                source.push_str(&format!(".globl f{member}_{i}\nf{member}_{i}: ret\n"));
                for step in 1..4 {
                    source.push_str(&format!(".long f{}_{i}-.\n", (member + step) % MEMBERS));
                }
            }
            t.obj(&format!("member{member}.s"), &source, &[])
        })
        .collect();
    t.archive("lib.a", &members.iter().map(|path| path.as_path()).collect::<Vec<_>>(), "rcs");
    for (edit, status) in [7, 8, 7].into_iter().enumerate() {
        t.objects.clear();
        let source = format!(".globl _start\n_start: call f0_0; mov ${status},%edi; mov $60,%eax; syscall\n");
        t.compile("entry.s", &source, &[]);
        // Without the last output, there is nothing to patch.
        let _ = std::fs::remove_file(t.path("gnu"));
        let link = |output: &str, cache: &str| {
            let mut command = std::process::Command::new(bald_bfd_executable());
            command.env("BALD_CACHE", cache).args(["--no-fork", "--stats"]).args(&t.objects);
            command.arg(t.path("lib.a")).arg("-o").arg(t.path(output)).output().unwrap()
        };
        let output = link("gnu", t.path("gnu.cache").to_str().unwrap());
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        assert_eq!(log.contains("archive-closure: reused 1 groups"), edit > 0, "{log}");
        assert_eq!(run(&t.path("gnu")).status.code(), Some(status));
        assert!(link("scratch", "0").status.success());
        assert!(std::fs::read(t.path("gnu")).unwrap() == std::fs::read(t.path("scratch")).unwrap(), "{log}");
    }
}
