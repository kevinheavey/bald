//! Mach-O `-r` keeps the inputs' linker optimization hints, at their
//! instructions' new addresses, as ld64 does: a final link of the partial
//! object can then relax the code as a direct link would.
#![cfg(any(target_os = "linux", windows))]

use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};

#[test]
fn macho_relocatable_keeps_optimization_hints() {
    let t = TestDir::new();
    let dir = t.dir.path();
    std::fs::write(dir.join("a.s"), ".text\n.globl _first\n.p2align 2\n_first:\n  nop\n  ret\n").unwrap();
    std::fs::write(
        dir.join("b.s"),
        ".text\n.globl _main\n.p2align 2\n_main:\nLloh0:\n  adrp x8, _y@GOTPAGE\nLloh1:\n  ldr x8, [x8, _y@GOTPAGEOFF]\n\
         Lloh2:\n  ldr w0, [x8]\n  ret\n.loh AdrpLdrGotLdr Lloh0, Lloh1, Lloh2\n.data\n.globl _y\n_y: .long 3\n",
    )
    .unwrap();
    for name in ["a", "b"] {
        let mc = command_in("llvm-mc", dir)
            .args(["-triple=arm64-apple-macos13", "-filetype=obj", &format!("{name}.s"), "-o", &format!("{name}.o")])
            .status()
            .unwrap();
        assert!(mc.success());
    }
    uncached_in(bald_executable(), dir)
        .args(["-flavor", "darwin", "-arch", "arm64", "-platform_version", "macos", "13", "13", "-r", "a.o", "b.o"])
        .args(["-o", "r.o"])
        .checked_output();
    let hints = command_in("llvm-objdump", dir).args(["--macho", "--link-opt-hints", "r.o"]).output().unwrap();
    let hints = String::from_utf8(hints.stdout).unwrap();
    // _main follows a.o's 8 bytes of code.
    assert!(hints.contains("AdrpLdrGotLdr"), "{hints}");
    let values: Vec<&str> = hints.lines().filter_map(|line| line.trim().strip_prefix("value ")).collect();
    assert_eq!(values, ["0x8", "0xc", "0x10"], "{hints}");
}
