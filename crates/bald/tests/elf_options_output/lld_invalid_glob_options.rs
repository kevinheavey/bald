#![cfg(target_os = "linux")]
//! LLD rejects a malformed glob in every option that takes one. A
//! non-numeric `--compress-sections` level is an error in LLD too, not a
//! warning.
use bald_test_support_base::elf_core::TestDir;

#[test]
fn malformed_globs_fail_the_link() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("t.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    for option in [
        "--shuffle-sections=[=1",
        "--remap-inputs=[=x",
        "-zdead-reloc-in-nonalloc=[=0",
        "--undefined-glob=[",
        "--warn-backrefs-exclude=[",
        "--compress-sections=[=zlib",
        "--why-live=[",
    ] {
        let (_, output) = t.link(&["-flavor", "ld.lld", option]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{option}");
        assert!(stderr.contains("invalid glob pattern, unmatched '['"), "{option}: {stderr}");
    }
    // Half an escape is an error too, even without a wildcard.
    for option in [
        "--shuffle-sections=x\\=1",
        "--undefined-glob=x\\",
        "--undefined-glob=x*\\",
        "--warn-backrefs-exclude=x\\",
        "--compress-sections=x\\=zlib",
        "--why-live=x\\",
    ] {
        let (_, output) = t.link(&["-flavor", "ld.lld", option]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{option}");
        assert!(stderr.contains("invalid glob pattern, stray '\\'"), "{option}: {stderr}");
    }
    t.link_ok(&["-flavor", "ld.lld", "--undefined-glob=x\\\\"]);
    // LLD reads the level with getAsInteger(0, unsigned): radix prefixes
    // count, a leading zero means octal, and an empty level is an error.
    for level in ["x", "", "00009", "0b2", "4294967296"] {
        let option = format!("--compress-sections=.debug_*=zlib:{level}");
        let (_, output) = t.link(&["-flavor", "ld.lld", &option]);
        assert!(!output.status.success(), "{option}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("non-negative integer compression level"), "{option}");
    }
    t.link_ok(&["-flavor", "ld.lld", "--compress-sections=.debug_*=zlib:0x3", "--compress-sections=.x=none:011"]);
    t.link_ok(&["-flavor", "ld.lld", "--shuffle-sections=.text*=1", "--why-live=[a-z]*"]);
}
