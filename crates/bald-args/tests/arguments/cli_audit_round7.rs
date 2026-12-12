//! Command lines from a seventh audit against GNU ld 2.44 and gold 1.16
//! that Bald reads differently. These are regression tests for open bugs:
//! each fails until its bug is fixed.

use crate::support::parsed::parsed;

/// gold reads `-R PATH` by `stat`: an existing file that is not a directory
/// is `--just-symbols`, anything else an rpath. Bald's `ld.gold` always took
/// it as an rpath (`RUNPATH [fooexe]`, `foo` left undefined).
#[test]
fn gold_r_naming_a_file_is_just_symbols() {
    let exe = std::env::current_exe().unwrap();
    let exe = exe.to_str().unwrap();
    for argv in [&["a.o", "-R", exe][..], &["a.o", &format!("-R{exe}")]] {
        let args = parsed("ld.gold", argv).unwrap();
        assert_eq!(args.elf.linking.just_symbols, [exe], "{argv:?}");
        assert!(args.common.rpath.is_empty(), "{argv:?}: {:?}", args.common.rpath);
    }
    let dir = std::env::temp_dir();
    let dir = dir.to_str().unwrap();
    let args = parsed("ld.gold", &["a.o", "-R", dir]).unwrap();
    assert_eq!(args.common.rpath, [dir]);
}

/// GNU ld's `-b`/`--format` takes any BFD target name the linker supports,
/// as a script's `TARGET(...)` already does in Bald. Bald refused all but a
/// few x86, AArch64, RISC-V 64 and PE names ("unsupported input format").
#[test]
fn gnu_format_takes_bfd_names_of_supported_targets() {
    for (program, format) in [
        ("riscv32-linux-gnu-ld.bfd", "elf32-littleriscv"),
        ("powerpc64le-linux-gnu-ld.bfd", "elf64-powerpcle"),
        ("aarch64-linux-gnu-ld.bfd", "elf64-bigaarch64"),
        ("arm-linux-gnueabihf-ld.bfd", "elf32-littlearm"),
        ("ld.bfd", "elf32-x86-64"),
        ("ld.bfd", "plugin"),
    ] {
        for spelling in [vec!["-b", format], vec!["--format", format], vec![&*format!("--format={format}")]] {
            let argv: Vec<&str> = ["a.o"].into_iter().chain(spelling.iter().copied()).chain(["b.o"]).collect();
            if let Err(error) = parsed(program, &argv) {
                panic!("{program} {argv:?}: {error}");
            }
        }
    }
}

/// gold and mold accept `-r` with `--gdb-index` (writing no index) and with
/// `--export-dynamic`, and mold with `--icf=all`; only lld refuses them.
/// Bald applied lld's partial-link conflicts to every ELF driver.
#[test]
fn gold_and_mold_relocatable_links_take_lld_conflicting_options() {
    for (program, option) in [
        ("ld.gold", "--gdb-index"),
        ("ld.gold", "--export-dynamic"),
        ("ld.mold", "--gdb-index"),
        ("ld.mold", "--export-dynamic"),
        ("ld.mold", "--icf=all"),
    ] {
        if let Err(error) = parsed(program, &["-r", "a.o", option]) {
            panic!("{program} -r {option}: {error}");
        }
    }
}
