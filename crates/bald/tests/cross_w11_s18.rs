#![cfg(target_os = "linux")]

use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::{CheckedCommand, bald, command_in, scratch_dir};

#[test]
fn loongarch_data_only_archive_member_does_not_select_the_float_abi() {
    bald_test_support_host_tools::skip_unless!(tools_available(&["llvm-mc", "llvm-objcopy", "llvm-ar"]));
    let dir = &scratch_dir();
    for (name, abi, source) in [
        ("main", "lp64d", ".globl _start\n_start: nop\n.data\n.quad value\n"),
        ("soft", "lp64s", ".data\n.globl value\nvalue: .word 42\n"),
    ] {
        let source = dir.write(&format!("{name}.s"), source);
        command_in("llvm-mc", dir)
            .args(["-triple=loongarch64", "-filetype=obj", &format!("-target-abi={abi}")])
            .input_output(&source, source.with_extension("o"))
            .checked_output();
    }
    command_in("llvm-objcopy", dir).args(["-R", ".text", "soft.o", "data.o"]).checked_output();
    command_in("llvm-ar", dir).args(["rcs", "lib.a", "data.o"]).checked_output();

    for inputs in [["main.o", "lib.a"], ["data.o", "main.o"]] {
        let out = bald(dir, "ld.bfd", &inputs);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let elf = std::fs::read(dir.join("a.out")).unwrap();
        assert_eq!(&elf[48..52], &0x43u32.to_le_bytes());
    }

    // Even an empty allocated .text makes the ABI binding.
    let out = bald(dir, "ld.bfd", &["main.o", "soft.o"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("soft.o") && err.contains("floating-point ABIs"), "{err}");
}
