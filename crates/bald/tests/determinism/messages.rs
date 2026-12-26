//! The messages about several inputs at any thread count: those of one thread,
//! in the order of the inputs.
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

const EH_FRAME: &str = "
 .section .eh_frame,\"a\",@unwind
 .long 20, 0
 .byte 9
 .asciz \"zR\"
 .uleb128 1
 .sleb128 -8
 .byte 16, 1, 0x1b, 12, 7, 8, 0x90, 1, 0, 0
";
const PROPERTY: &str = "
 .section .note.gnu.property,\"a\",@note
 .p2align 3
 .long 4, 16, 5
 .asciz \"GNU\"
 .long 0xc0000002, 7, 3, 0
";
const DISCARDED: &str = "
 .section .foo,\"ax\"
local: nop
 .text
 call local+1
";
const LOCAL_EXEC: &str = "
 .hidden tls
 movl %fs:tls@tpoff, %eax
";

/// Objects of which every third from the 16th on has `bad`. The first ones take the longest.
fn objects(dir: &Path, bad: &str) -> Vec<String> {
    let mut names = Vec::new();
    let start = " .globl _start\n_start: ret\n .section .tdata,\"awT\"\n .globl tls\n .hidden tls\ntls: .long 0\n";
    for index in 0..48 {
        let mut source = String::from(if index == 0 { start } else { " .text\n" });
        for section in 0..if index < 24 { 300 } else { 1 } {
            writeln!(source, " .section .text.f{index}_{section},\"ax\"\n call _start").unwrap();
        }
        if index >= 16 && index % 3 == 1 {
            source.push_str(bad);
        }
        let name = format!("o{index}.o");
        std::fs::write(dir.join("o.s"), source).unwrap();
        assert!(Command::new("as").args(["--64", "o.s", "-o", &name]).current_dir(dir).status().unwrap().success());
        names.push(name);
    }
    names
}

#[test]
fn messages_have_the_order_of_the_inputs() {
    skip_unless!(
        cfg!(all(target_os = "linux", target_arch = "x86_64")) && available("as"),
        "skipping: not an x86-64 Linux host with as"
    );
    for (bad, args, all, message) in [
        (EH_FRAME, &["-flavor", "ld.bfd", "--eh-frame-hdr"][..], true, "error in "),
        (PROPERTY, &["-flavor", "ld.bfd"], true, "corrupt"),
        (DISCARDED, &["-flavor", "ld.bfd", "--discard-section=.foo"], false, "discarded section"),
        (LOCAL_EXEC, &["-flavor", "ld.lld", "-shared", "--noinhibit-exec"], true, "R_X86_64_TPOFF32"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let objects = objects(dir.path(), bad);
        let link = |threads: usize| {
            let out = Command::new(env!("CARGO_BIN_EXE_bald"))
                .args(args)
                .args([&format!("--threads={threads}"), "-o", "out"])
                .args(&objects)
                .current_dir(dir.path())
                .env("BALD_CACHE", "0")
                .output()
                .unwrap();
            String::from_utf8(out.stderr).unwrap()
        };
        let expected = link(1);
        assert!(expected.contains(message), "{args:?}: {expected}");
        let named: Vec<usize> = expected
            .lines()
            .filter(|line| line.contains(message))
            .map(|line| {
                let digits = line.split("o").filter_map(|part| part.split_once(".o").or(part.split_once('.')));
                digits.filter_map(|(number, _)| number.parse().ok()).next().unwrap()
            })
            .collect();
        let bad = (16..48).filter(|index| index % 3 == 1);
        assert_eq!(named, bad.take(if all { 11 } else { 1 }).collect::<Vec<_>>(), "{expected}");
        for round in 0..12 {
            let threads = [2, 4, 8][round % 3];
            assert_eq!(link(threads), expected, "{args:?}, {threads} threads");
        }
    }
}
