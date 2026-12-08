//! Command-line handling: `-m` emulations, incremental links and
//! `--export-dynamic-symbol` under LTO.

use super::*;

/// Gold PR 19172 (and its duplicate 19200): after gold started checking
/// `-m`, the GNU ld emulation names that build systems pass (`aarch64linux`,
/// `armelf_linux_eabi`, `elf32ppclinux`) were rejected as "unrecognised
/// output emulation". Those names must be accepted for matching inputs.
#[test]
fn pr_19172_gnu_ld_emulation_names_accepted() {
    let cases = [
        ("aarch64-linux-gnu-as", "aarch64linux", ".globl _start\n_start: ret\n"),
        ("arm-linux-gnueabihf-as", "armelf_linux_eabi", ".globl _start\n_start: bx lr\n"),
        ("powerpc-linux-gnu-as", "elf32ppclinux", ".globl _start\n_start: blr\n"),
    ];
    for (assembler, emulation, source) in cases {
        let Some(f) = Fixture::new(&[assembler]) else { continue };
        f.gas(assembler, "start", source, &[]);
        f.gold_ok(&["-m", emulation, "start.o", "-o", "out"]);
        assert!(f.path("out").exists(), "-m {emulation}: no output");
    }
}

/// Gold PR 19197: the kernel's x86 boot setup links `gcc -m16` objects with
/// `-m elf_x86_64` and a script saying `OUTPUT_FORMAT("elf32-i386")`; gold
/// refused the inputs as incompatible with the `-m` emulation. GNU ld lets
/// the script's OUTPUT_FORMAT override `-m` and writes an ELF32 i386 file.
#[test]
#[ignore = "Bald shares gold PR 19197: `-m elf_x86_64` wins over the script's OUTPUT_FORMAT(elf32-i386) and the i386 input is rejected"]
fn pr_19197_output_format_overrides_m_option() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "foo.c", "void foo(void) {}\n", &["-m16"]);
    f.write("setup.ld", "OUTPUT_FORMAT(\"elf32-i386\", \"elf32-i386\", \"elf32-i386\")\nOUTPUT_ARCH(i386)\n");
    f.gold_ok(&["-m", "elf_x86_64", "-T", "setup.ld", "foo.o", "-o", "setup"]);
    let header = f.readelf(&["-h"], "setup");
    assert!(header.contains("ELF32") && header.contains("Intel 80386"), "{header}");
}

/// Gold PR 19959 (and 20108): `--incremental` together with `-s` tripped an
/// internal assertion in `write_info_blocks`. The combination must either
/// be diagnosed cleanly or produce a working program, on the first link and
/// on the incremental relink.
#[test]
fn pr_19959_incremental_with_strip_all_no_internal_error() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "test.c", "int main(int argc, char **argv) { return 0; }\n", &[]);
    for round in 0..2 {
        let out = f.driver_link("gcc", &["-fno-use-linker-plugin", "-Wl,--incremental", "-s", "-o", "test", "test.o"]);
        let text = no_crash(&out, "--incremental -s");
        assert!(!text.contains("internal error"), "round {round}: {text}");
        if out.status.success() {
            assert!(f.exec("test").status.success(), "round {round}: stripped incremental output does not run");
        }
    }
}

/// Gold PR 20245: an incremental link of a program with no PLT at all (all
/// calls through the GOT, as glibc's `_start` came to do) crashed in
/// `first_plt_entry_offset` on a null PLT. Such a program must link
/// incrementally, relink after a change and run.
#[test]
fn pr_20245_incremental_link_without_plt() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    for code in [7, 9] {
        let source = format!(
            "#include <stdlib.h>\n#include <unistd.h>\nvoid _start(void) {{ if (write(1, \"ok\\n\", 3) != 3) exit(1); exit({code}); }}\n"
        );
        f.cc("gcc", "start.c", &source, &["-O2", "-fno-plt", "-fno-pie"]);
        let relocs = f.readelf(&["-r"], "start.o");
        assert!(relocs.contains("R_X86_64_GOTPCRELX"), "expected GOT calls:\n{relocs}");
        f.driver_link_ok("gcc", &["-no-pie", "-nostartfiles", "-Wl,--incremental", "start.o", "-o", "noplt"]);
        let run = f.exec("noplt");
        assert_eq!(run.status.code(), Some(code), "{}{}", stdout(&run), stderr(&run));
        assert_eq!(stdout(&run), "ok\n");
    }
}

/// Gold PR 19887: `--export-dynamic-symbol=f` was ignored for symbols
/// defined in LTO IR, so the plugin saw `f` as PREVAILING_DEF_IRONLY and
/// could drop or localize it. `f` must end up exported in `.dynsym`.
#[test]
fn pr_19887_export_dynamic_symbol_for_lto_symbol() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("lto.c", "void f(void) {}\nint main(void) { return 0; }\n");
    f.driver_link_ok("gcc", &["-flto", "-O2", "lto.c", "-Wl,--export-dynamic-symbol=f", "-o", "lto"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "lto");
    let exported = dynsyms.lines().any(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        fields.len() >= 8 && fields[7] == "f" && fields[3] == "FUNC" && fields[6] != "UND"
    });
    assert!(exported, "f is not exported:\n{dynsyms}");
}
