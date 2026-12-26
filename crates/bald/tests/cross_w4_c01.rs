use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::{available, read_at_va, readelf, readelf_stdout, sym_addr};
use bald_test_support_drivers::uncached;
use bald_test_support_incremental::assemble;

#[test]
fn gnu_riscv_relative_word_width() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    if !available("clang")
        || !available(readelf())
        || !available("llvm-nm")
        || !assemble(path, "riscv32-linux-gnu", "probe", ".text\nret\n").status.success()
    {
        eprintln!("skipping: need RISC-V clang, readelf and llvm-nm");
        return;
    }
    let image = path.join("pie");
    let source = ".globl _start\n.hidden _start\n_start: ret\n.data\nslot: .quad _start-0xe000, fixed-2\n";
    for target in ["riscv32-linux-gnu", "riscv64-linux-gnu"] {
        let asm = assemble(path, target, "word", source);
        assert!(asm.status.success(), "{asm:?}");
        for mode in ["--no-apply-dynamic-relocs", "--apply-dynamic-relocs"] {
            let out = uncached(bald_executable())
                .args(["--flavor", "ld.bfd", "--no-fork", "-pie", "-Ttext=0x4000", "--defsym=fixed=1", mode])
                .arg(path.join("word.o"))
                .arg("-o")
                .arg(&image)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            let relocs = readelf_stdout(&["-Wr"], &image);
            let slot = sym_addr(&image, "slot");
            let places: Vec<_> = relocs
                .lines()
                .filter(|line| line.contains("R_RISCV_RELATIVE"))
                .map(|line| u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap())
                .collect();
            assert_eq!(places, [slot], "{relocs}");
            let value = 0x4000_u64.wrapping_sub(0xe000);
            let expected = match (mode, target) {
                ("--no-apply-dynamic-relocs", _) => 0,
                (_, "riscv32-linux-gnu") => value & 0xffff_ffff,
                _ => value,
            };
            let bytes = read_at_va(&image, slot, 16);
            assert_eq!(bytes[..8], expected.to_le_bytes(), "{target} {mode}");
            assert_eq!(bytes[8..], u64::MAX.to_le_bytes(), "{target} {mode} fixed");
        }
    }
}
