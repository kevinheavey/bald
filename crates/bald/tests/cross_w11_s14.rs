#![cfg(target_os = "linux")]

use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, uncached};

#[test]
fn arm_unwind_bounds_with_replacement_script() {
    let Some(t) = TestDir::requiring(&["llvm-mc", "readelf"], "need llvm-mc and readelf") else {
        return;
    };
    let obj = llvm_mc_file(
        t.dir.path(),
        "armv7-linux-gnueabihf",
        &[],
        "bounds",
        ".global _start\n.weak __exidx_start, __exidx_end\n_start: .word __exidx_start, __exidx_end\n",
    );
    let live = llvm_mc_file(
        t.dir.path(),
        "armv7-linux-gnueabihf",
        &[],
        "live",
        ".section .text.live,\"ax\"\n.fnstart\n.cantunwind\nnop\n.fnend\n",
    );
    let image = t.path("image");
    // GNU's default script supplies the names. LLD supplies them for the
    // output named .ARM.exidx, even when the table has no entries.
    for (flavor, table, words) in [
        ("ld.bfd", ".ARM.exidx 0x20000", "00000000 00000000"),
        ("ld.lld", ".ARM.exidx 0x20000", "00000200 00000200"),
        ("ld.lld", ".other 0x20000", "00000000 00000000"),
        ("ld.lld", "/DISCARD/", "00000000 00000000"),
    ] {
        let script = t.write(
            "bounds.ld",
            format!("SECTIONS {{ .text 0x10000 : {{ *(.text*) }} {table} : {{ *(.ARM.exidx*) }} }}"),
        );
        uncached(bald_executable())
            .args(["--flavor", flavor, "-T"])
            .arg(script)
            .arg(&obj)
            .args((flavor == "ld.bfd").then_some(&live))
            .arg("-o")
            .arg(&image)
            .checked_output();
        let dump = readelf_stdout(&["-x", ".text"], &image);
        assert!(dump.contains(words), "{flavor} {table}: {dump}");
    }
}
