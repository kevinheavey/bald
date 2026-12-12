#![cfg(target_os = "linux")]
//! GNU ld refuses an AArch64 conditional branch (TBZ, CBZ, B.cond) to a
//! strongly undefined symbol, whose PLT entry ±32 KiB or ±1 MiB may not
//! reach; a weak undefined one stays a branch to zero.

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::{command_in, uncached_in};

#[test]
fn gnu_aarch64_conditional_branch_to_undefined() {
    let dir = std::env::temp_dir().join(format!("bald-a64-condbr-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let link = |source: &str| {
        std::fs::write(dir.join("c.s"), source).unwrap();
        let mc = command_in("llvm-mc", &dir)
            .args(["-triple=aarch64-linux-gnu", "-filetype=obj", "c.s", "-o", "c.o"])
            .status()
            .unwrap();
        assert!(mc.success());
        let out = uncached_in(bald_bfd_executable(), &dir)
            .args(["-flavor", "ld.bfd", "-shared", "c.o", "-o", "out.so"])
            .output()
            .unwrap();
        (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    let (ok, stderr) = link(".text\n.globl foo\nfoo: tbz x0, 1, bar\nret\n");
    assert!(!ok && stderr.contains("conditional branch to undefined symbol `bar' not allowed"), "{stderr}");
    let (ok, stderr) = link(".text\n.globl foo\n.weak bar\nfoo: cbz x0, bar\nret\n");
    assert!(ok, "{stderr}");
}
