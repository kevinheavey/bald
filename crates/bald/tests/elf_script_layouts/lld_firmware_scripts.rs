#![cfg(target_os = "linux")]
use crate::support::{bald_lld, section_rows};
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, uncached_in, write_fixture};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Compiles freestanding C `source` for `target` with clang into `dir/name.o`.
fn clang(dir: &Path, target: &str, name: &str, source: &str) -> PathBuf {
    let src = write_fixture(dir.join(format!("{name}.c")), source);
    let obj = dir.join(format!("{name}.o"));
    Command::new("clang")
        .arg(format!("--target={target}"))
        // The orphan-ranking fixture needs small-data sections regardless of
        // the compiler release's default threshold.
        .args(target.starts_with("riscv").then_some("-msmall-data-limit=8"))
        .args(["-O2", "-ffreestanding", "-fno-pic", "-fno-asynchronous-unwind-tables", "-c"])
        .input_output(&src, &obj)
        .checked_output();
    obj
}

/// Links `obj` with bald as `ld.lld -T script`.
fn link(dir: &Path, script: &str, obj: &Path, out: &str) -> PathBuf {
    let script_path = write_fixture(dir.join(format!("{out}.ld")), script);
    let exe = dir.join(out);
    uncached_in(bald_lld(dir), dir).arg("-T").arg(&script_path).input_output(obj, &exe).checked_output();
    exe
}

/// `(address, flags)` of section `name` from `llvm-readelf -SW`.
fn section(image: &Path, name: &str) -> Option<(u64, String)> {
    let out = Command::new("llvm-readelf").arg("-SW").arg(image).output().unwrap();
    section_rows(&String::from_utf8_lossy(&out.stdout)).find(|f| f.first() == Some(&name)).map(|fields| {
        let flags = if fields.len() >= 10 { fields[6].to_owned() } else { String::new() };
        (u64::from_str_radix(fields[2], 16).unwrap(), flags)
    })
}

/// Value of symbol `name` from `llvm-nm`.
fn symbol(image: &Path, name: &str) -> Option<u64> {
    let out = Command::new("llvm-nm").arg(image).output().unwrap();
    String::from_utf8_lossy(&out.stdout).lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() == 3 && fields[2] == name).then(|| u64::from_str_radix(fields[0], 16).unwrap())
    })
}

fn run(qemu: &str, exe: &Path) -> Option<i32> {
    Command::new(qemu).arg(exe).output().unwrap().status.code()
}

/// LLD ranks RISC-V `.sbss` before every other NOBITS section
/// (`getSectionRank`: `.sdata` and NOBITS sections other than `.sbss` get the
/// extra low bit, "to make GP relaxation more profitable and match GNU ld"), so
/// an orphan `.sbss` (gcc/clang put small zero-initialized variables there; the
/// script names only `*(.bss .bss.*)`) is placed after `.sdata` and before
/// `.bss`, below `_end`. LLD 23.1.1 (and 18) link the program below with
/// `ready` at 0x11004, `_end` 0x11010, and it exits 0.
#[test]
fn lld_riscv_orphan_sbss_is_placed_before_bss_and_below_end() {
    let Some(scratch) = TestDir::requiring(&["clang", "llvm-nm"], "clang/llvm-nm missing") else {
        return;
    };
    let dir = scratch.dir.path();
    let obj = clang(
        dir,
        "riscv64-linux-gnu",
        "heap",
        "int ready;\nint counter = 7;\nlong table[8] = {1, 2, 3};\nchar buf[64];\nextern char end[];\n\
         static void sys_exit(long code) {\n\
         \x20   register long a0 __asm__(\"a0\") = code;\n\
         \x20   register long a7 __asm__(\"a7\") = 93;\n\
         \x20   __asm__ volatile(\"ecall\" : : \"r\"(a0), \"r\"(a7));\n\
         \x20   for (;;) {}\n}\n\
         void _start(void) {\n\
         \x20   volatile char *heap = end;\n\
         \x20   for (int i = 0; i < 16; i++) heap[i] = 0x5a;\n\
         \x20   sys_exit(ready + counter - 7);\n}\n",
    );
    let script = "OUTPUT_ARCH(riscv)\nENTRY(_start)\nSECTIONS\n{\n  . = 0x10000;\n\
        \x20 .text : { *(.text .text.*) }\n  .rodata : { *(.rodata .rodata.*) }\n\
        \x20 . = ALIGN(0x1000);\n  .data : { *(.data .data.*) }\n\
        \x20 .bss : { __bss_start = .; *(.bss .bss.*) *(COMMON) __bss_end = .; }\n\
        \x20 . = ALIGN(16);\n  _end = .;\n  PROVIDE(end = .);\n}\n";
    let exe = link(dir, script, &obj, "fw");
    let (sbss, _) = section(&exe, ".sbss").expect(".sbss");
    let (bss, _) = section(&exe, ".bss").expect(".bss");
    let end = symbol(&exe, "_end").unwrap();
    assert!(
        sbss < bss && sbss < end,
        "LLD places the orphan .sbss before .bss and below _end: .sbss {sbss:#x}, .bss {bss:#x}, _end {end:#x}"
    );
    if available("qemu-riscv64-static") {
        assert_eq!(run("qemu-riscv64-static", &exe), Some(0), "the heap at `end` must not overlap `ready`");
    }
}

/// LLD keeps an output section whose description has assignments even when no
/// input matches it; it stays allocated (flags from the previous section,
/// `.bss` NOBITS) at the current address. LLD 23.1.1 (and 18) give the program
/// below (clang objects with initialized data but no zero-initialized data, so
/// no `.bss` input at all) `.bss` and the following `.heap (NOLOAD)` at
/// 0x10001004, `_sbss`/`_ebss` 0x10001004, a RW PT_LOAD covering the heap, and
/// it exits 0. Any other name (`.bss2`, `.noinit`, `.sbss`) or `. += n` links
/// as LLD. The fuzzer hit it with `--gc-sections` removing every `.bss` input.
#[test]
fn lld_empty_bss_with_a_no_op_align_stays_allocated() {
    let Some(scratch) = TestDir::requiring(&["clang", "llvm-nm", "llvm-readelf"], "clang/llvm tools missing") else {
        return;
    };
    let dir = scratch.dir.path();
    let obj = clang(
        dir,
        "aarch64-linux-gnu",
        "h64",
        "extern char _sbss[], _ebss[], _heap_end[];\nint counter = 7;\n\
         static void sys_exit(long code) {\n\
         \x20   register long x0 __asm__(\"x0\") = code;\n\
         \x20   register long x8 __asm__(\"x8\") = 93;\n\
         \x20   __asm__ volatile(\"svc 0\" : : \"r\"(x0), \"r\"(x8));\n\
         \x20   for (;;) {}\n}\n\
         void _start(void) {\n\
         \x20   for (volatile char *p = _sbss; p < _ebss; p++) *p = 0;\n\
         \x20   volatile char *heap = _ebss;\n\
         \x20   for (int i = 0; i < 16; i++) heap[i] = (char)i;\n\
         \x20   sys_exit(heap[15] + counter - 22);\n}\n",
    );
    let script = "ENTRY(_start)\nSECTIONS\n{\n  . = 0x10000000;\n  .text : { *(.text .text.*) }\n\
        \x20 .rodata : { *(.rodata .rodata.*) }\n  . = ALIGN(0x1000);\n  .data : { *(.data .data.*) }\n\
        \x20 .bss :\n  {\n    _sbss = .;\n    *(.bss .bss.*)\n    . = ALIGN(4);\n    _ebss = .;\n  }\n\
        \x20 .heap (NOLOAD) : { . += 0x1000; _heap_end = .; }\n}\n";
    let exe = link(dir, script, &obj, "fw");
    let (bss, flags) = section(&exe, ".bss").expect(".bss");
    assert!(flags.contains('A'), "LLD keeps the empty .bss allocated, got flags {flags:?} at {bss:#x}");
    assert_eq!(symbol(&exe, "_ebss"), Some(0x1000_1004), "LLD: _ebss follows .data");
    if available("qemu-aarch64-static") {
        assert_eq!(run("qemu-aarch64-static", &exe), Some(0), "the heap at _ebss must be mapped");
    }
}

/// An empty `.bss` after an `ALIGN` in a `PHDRS` LOAD of read-only data
/// stretched that LOAD's memory past its file bytes. Loaders cannot zero
/// memory in a read-only segment, so they refused a program LLD's link runs.
#[test]
fn lld_empty_bss_does_not_stretch_a_read_only_phdrs_load() {
    let Some(scratch) = TestDir::requiring(&["clang", "llvm-nm", "llvm-readelf"], "clang/llvm tools missing") else {
        return;
    };
    let dir = scratch.dir.path();
    let obj = clang(
        dir,
        "aarch64-linux-gnu",
        "ro",
        "extern const volatile int seven;\nconst volatile int seven = 7;\n\
         void _start(void) {\n\
         \x20   register long x0 __asm__(\"x0\") = seven - 7;\n\
         \x20   register long x8 __asm__(\"x8\") = 93;\n\
         \x20   __asm__ volatile(\"svc 0\" : : \"r\"(x0), \"r\"(x8));\n\
         \x20   for (;;) {}\n}\n",
    );
    let script = "ENTRY(_start)\nPHDRS { code PT_LOAD; data PT_LOAD; }\nSECTIONS\n{\n  .text 0x300000 : { *(.text .text.*) } :code\n\
        \x20 .rodata 0x600000 : { *(.rodata .rodata.*) } :data\n  . = ALIGN(0x10000);\n\
        \x20 .bss : { *(.bss .bss.*) } :data\n}\n";
    let exe = link(dir, script, &obj, "ro-fw");
    if available("qemu-aarch64-static") {
        assert_eq!(run("qemu-aarch64-static", &exe), Some(0), "the read-only LOAD must stay loadable");
    }
}

/// Under `-n`/`--nmagic` and `-N`/`--omagic` LLD disables paging and sets both
/// page sizes to 1 (`getMaxPageSize`/`getCommonPageSize` return 1), so
/// `CONSTANT(MAXPAGESIZE)` and `CONSTANT(COMMONPAGESIZE)` are 1 in the script.
/// LLD 23.1.1 (and 18) put `.data` right after `.text` (0x40000024, after the
/// 0x12-byte `.text` at 0x40000010) and define `psz = csz = 1`.
#[test]
fn lld_nmagic_script_page_size_constants_are_one() {
    let Some(scratch) = TestDir::requiring(&["clang", "llvm-nm", "llvm-readelf"], "clang/llvm tools missing") else {
        return;
    };
    let dir = scratch.dir.path();
    let obj = clang(
        dir,
        "thumbv7em-none-eabi",
        "fw",
        "int counter = 5;\nvoid Reset_Handler(void) { counter++; for (;;) {} }\n",
    );
    let script = "ENTRY(Reset_Handler)\nSECTIONS\n{\n  . = 0x40000000;\n  .text : { *(.text .text.*) }\n\
        \x20 . = ALIGN(CONSTANT(MAXPAGESIZE));\n  .data : { *(.data .data.*) }\n\
        \x20 psz = CONSTANT(MAXPAGESIZE);\n  csz = CONSTANT(COMMONPAGESIZE);\n}\n";
    std::fs::write(dir.join("fw.ld"), script).unwrap();
    for magic in ["--nmagic", "-N"] {
        let exe = dir.join(format!("fw{magic}"));
        let result = uncached_in(bald_lld(dir), dir)
            .args(["-T", "fw.ld"])
            .arg(&obj)
            .arg(magic)
            .output_file(&exe)
            .output()
            .unwrap();
        assert!(result.status.success(), "bald ld.lld {magic}: {}", String::from_utf8_lossy(&result.stderr));
        assert_eq!(symbol(&exe, "psz"), Some(1), "{magic}: LLD's CONSTANT(MAXPAGESIZE) is 1");
        assert_eq!(symbol(&exe, "csz"), Some(1), "{magic}: LLD's CONSTANT(COMMONPAGESIZE) is 1");
        let text = section(&exe, ".text").unwrap().0;
        let data = section(&exe, ".data").unwrap().0;
        assert!(data < text + 0x100, "{magic}: LLD places .data right after .text: .text {text:#x}, .data {data:#x}");
    }
}

/// `.last` goes back to the first LOAD between the `.data` and the `.bss` of the second, which then had no bytes in
/// the file: its size there was taken from `.bss` alone. LLD refuses such a script, GNU ld loads the data.
#[test]
fn data_is_loaded_when_another_segment_comes_before_its_bss() {
    let Some(scratch) = TestDir::requiring(&["clang"], "clang missing") else { return };
    let dir = scratch.dir.path();
    let source = "volatile int seven = 7;\nvolatile int zero;\n\
                  __attribute__((section(\".last\"))) const volatile int last = 35;\n\
                  void _start(void) {\n  long code = seven + zero + last;\n\
                  \x20 __asm__ volatile(\"syscall\" : : \"a\"(60L), \"D\"(code));\n  for (;;) {}\n}\n";
    let obj = clang(dir, "x86_64-linux-gnu", "fw", source);
    let script = "ENTRY(_start)\nMEMORY { rom : ORIGIN = 0x100000, LENGTH = 1M ram : ORIGIN = 0x200000, LENGTH = 1M }\n\
                  PHDRS { a PT_LOAD; b PT_LOAD; }\n\
                  SECTIONS { .text : { *(.text .text.*) } >rom :a .data : { *(.data) } >ram :b\n\
                  .last : { *(.last) } >rom :a .bss : { *(.bss) } >ram :b }\n";
    let exe = link(dir, script, &obj, "between");
    if cfg!(target_arch = "x86_64") {
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42));
    }
}
