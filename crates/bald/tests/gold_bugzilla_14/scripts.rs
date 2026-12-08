//! Linker scripts and version scripts.

use super::*;

/// Gold PR 24996: the ternary operator in linker-script expressions always
/// yielded its second operand, so `0 ? 2 : 1` was 2 and all three ASSERTs
/// below failed. `c ? a : b` must pick `a` when `c` is non-zero, else `b`.
#[test]
fn pr_24996_script_ternary_picks_the_right_operand() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm("s", ".globl _start\n_start:\n  ret\n");
    f.write(
        "t.ld",
        "ASSERT(2 == (3 ? 2 : 1), \"Should return 2\")\n\
         ASSERT(1 == (0 ? 2 : 1), \"Should return 1\")\n\
         ASSERT(3 != (3 ? 2 : 1), \"Should not return 3\")\n\
         SECTIONS { .text : { *(.text) } }\n\
         tval1 = 3 ? 2 : 1;\n\
         tval2 = 0 ? 2 : 1;\n\
         tval3 = (. > 0) ? 0x30 : 0x40;\n",
    );
    f.gold_ok(&["-T", "t.ld", "s.o", "-o", "out"]);
    assert_eq!(f.symbol("out", "tval1"), Some(2));
    assert_eq!(f.symbol("out", "tval2"), Some(1));
    assert_eq!(f.symbol("out", "tval3"), Some(0x30));
}

/// The fdpp/FreeDOS kernel script from gold PR 25253: every output section
/// has VMA 0 and is placed by its load address; `/DISCARD/ : { *(.*) }`
/// drops all dot-named input sections.
const FDPP_SCRIPT: &str = r#"OUTPUT_FORMAT(binary)
DOS_PSP = 0x60;
MEMOFS = DOS_PSP * 16;
PGROUP = (MEMOFS + LOADADDR(.ptext)) / 16;
LGROUP = (MEMOFS + LOADADDR(.ltext)) / 16;
DGROUP = (MEMOFS + LOADADDR(.data)) / 16;
TGROUP = (MEMOFS + LOADADDR(.text)) / 16;
IGROUP = (MEMOFS + LOADADDR(.itext)) / 16;
I_GROUP = (MEMOFS + LOADADDR(.idata)) / 16;
INITSIZE = SIZEOF(.itext) + SIZEOF(.idata) + SIZEOF(.ibss);
SECTIONS
  {
    .ptext 0 : AT (0) { *(PSP) }
    .ltext 0 : AT (ALIGN(LOADADDR(.ptext) + SIZEOF(.ptext), 16)) {
      *(_IRQTEXT) *(_LOWTEXT) *(_IO_TEXT) *(_IO_FIXED_DATA)
    }
    .data 0 : AT (ALIGN(LOADADDR(.ltext) + SIZEOF(.ltext), 16)) {
      *(_FIXED_DATA) *(_BSS) *(_DATA) *(_DATAEND) *(CONST) *(CONST2) *(DYN_DATA)
      ASSERT(. <= 0xfff8, "Error: too large for a small-model .exe file.");
    }
    .text 0 : AT (ALIGN(LOADADDR(.data) + SIZEOF(.data), 16)) {
      *(HMA_TEXT_START) *(HMA_TEXT) *(HMA_TEXT_END)
      ASSERT(. <= 0x10000, "Error: too large for a small-model .exe file.");
    }
    .itext 0 : AT (ALIGN(LOADADDR(.text) + SIZEOF(.text), 16)) {
      *(INIT_TEXT_START) *(INIT_TEXT) *(INIT_TEXT_END)
      ASSERT(. <= 0x10000, "Error: too large for a small-model .exe file.");
    }
    .idata 0 : AT (ALIGN(LOADADDR(.itext) + SIZEOF(.itext), 16)) { *(ID_B) *(ID_E) }
    .ibss SIZEOF(.idata) (NOLOAD) : AT (LOADADDR(.idata) + SIZEOF(.idata)) { *(IB_B) *(IB_E) }
    .istack 0 (NOLOAD) : AT (ALIGN(LOADADDR(.ibss) + SIZEOF(.ibss), 16)) {
      *(_STACK)
      . = 0x1000;
    }
    /DISCARD/ : { *(.*) }
  }
"#;

/// Gold PR 25253: the fdpp kernel script (sections all at VMA 0, placed by
/// `AT(...)` load addresses computed from `LOADADDR`/`SIZEOF`, plus
/// `/DISCARD/ : { *(.*) }`) made gold die with an internal error in
/// `Output_section::address`. The link must succeed and lay the sections
/// out by load address in the binary, as GNU ld does.
#[test]
#[ignore = "Bald has this bug (gold PR 25253): ld.lld 18 also rejects `/DISCARD/ : { *(.*) }` (\"discarding .shstrtab\") (gold PR 25253)"]
fn pr_25253_vma_zero_sections_placed_by_loadaddr() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.gas(
        "as",
        "kernel",
        ".section PSP,\"a\"\n.fill 256,1,1\n\
         .section _LOWTEXT,\"ax\"\n.byte 2,2,2\n\
         .section _FIXED_DATA,\"a\"\n.byte 3,3\n\
         .section _DATA,\"aw\"\n.byte 4\n\
         .section HMA_TEXT,\"ax\"\n.byte 5\n\
         .section INIT_TEXT,\"ax\"\n.byte 6\n\
         .section ID_B,\"a\"\n.byte 7\n\
         .section IB_E,\"a\",@nobits\n.zero 16\n",
        &["--32"],
    );
    f.write("kernel.ld", FDPP_SCRIPT);
    f.gold_ok(&["-Tkernel.ld", "kernel.o", "-o", "kernel.bin"]);
    // What GNU ld writes: each group at its 16-byte aligned load address.
    let mut expected = vec![1u8; 0x100];
    for (load, bytes) in [(0x100, &[2u8, 2, 2][..]), (0x110, &[3, 3, 4]), (0x120, &[5]), (0x130, &[6]), (0x140, &[7])] {
        expected.resize(load, 0);
        expected.extend_from_slice(bytes);
    }
    assert_eq!(std::fs::read(f.path("kernel.bin")).unwrap(), expected);
}

/// Gold PR 24527: names inside `extern "C++" { ... }` in a version script
/// were only matched against demangled C++ names, so plain symbols such as
/// `CPLUSPLUS_text` were made local where GNU ld exports them (the demangled
/// form of a non-mangled name is the name itself). (Bald rejects
/// `extern "Java"` outright, so only the C and C++ blocks are checked.)
#[test]
fn pr_24527_extern_cxx_block_matches_plain_names() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm(
        "test",
        ".data\n.globl C_data\nC_data: .long 0\n\
         .text\n.globl C_text\nC_text: ret\n\
         .data\n.globl CPLUSPLUS_data\nCPLUSPLUS_data: .long 0\n\
         .text\n.globl CPLUSPLUS_text\nCPLUSPLUS_text: ret\n\
         .data\n.globl XXX_1\nXXX_1: .long 0\n\
         .text\n.globl XXX_3\nXXX_3: ret\n",
    );
    f.write(
        "test.map",
        "{\n  global:\n    extern \"C\" {\n      C_*;\n    };\n    extern \"C++\" {\n      CPLUSPLUS_*;\n    };\n  local:\n    *;\n};\n",
    );
    f.gold_ok(&["-shared", "--version-script=test.map", "test.o", "-o", "test.so"]);
    let dynsyms = f.readelf(&["--dyn-syms"], "test.so");
    let global =
        |name: &str| dynsyms.lines().any(|l| l.contains(" GLOBAL ") && l.split_whitespace().nth(7) == Some(name));
    for name in ["C_data", "C_text", "CPLUSPLUS_data", "CPLUSPLUS_text"] {
        assert!(global(name), "{name} must be exported:\n{dynsyms}");
    }
    for name in ["XXX_1", "XXX_3"] {
        assert!(!global(name), "{name} must be local:\n{dynsyms}");
    }
}

/// Gold PR 25159: linking an executable against a shared library that
/// defines `__gentoo_check_ldflags__` (via `--defsym`) while defining it
/// again with `--defsym` (twice) under a `VERS_6.0 { global: *; }` version
/// script hit an internal error in `define_default_version`. The link must
/// succeed, the symbol getting the script's version.
#[test]
fn pr_25159_defsym_over_shared_definition_with_version_script() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("x.c", "int main() {\n  return 0;\n}\n");
    f.write("x.map", " VERS_6.0 {\n     \t global:\n     \t\t *;\n     };\n");
    f.driver_link_ok("gcc", &["-shared", "-fPIC", "-o", "libx.so", "x.c", "-Wl,--defsym=__gentoo_check_ldflags__=0"]);
    f.driver_link_ok(
        "gcc",
        &[
            "libx.so",
            "-Wl,--defsym=__gentoo_check_ldflags__=0",
            "-Wl,--version-script=./x.map",
            "-Wl,--defsym=__gentoo_check_ldflags__=0",
            "-o",
            "a.out",
        ],
    );
    assert!(f.exec("a.out").status.success());
    let dynsyms = f.readelf(&["--dyn-syms"], "a.out");
    assert!(dynsyms.contains("__gentoo_check_ldflags__@@VERS_6.0"), "{dynsyms}");
}
