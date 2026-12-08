//! AArch64 reproducers.

use bald_test_support_base::elf_core::TestDir;

use crate::support::{bytes_at, lld, lld_ok, mc, mc_targets, readelf, stderr, symbol_value, tool, write};

const AARCH64: &str = "aarch64-linux-gnu";

/// LLD #41851: `__efistub_stext_offset = stext - _text;` appears before
/// `_text = .` is assigned; LLD decided the difference of two section-relative
/// symbols was not absolute and refused an R_AARCH64_ABS32 to it in a PIE
/// ("dynamic relocation in readonly segment"). The value is an absolute 0.
#[test]
fn lld_41851_symbol_difference_defined_before_its_operand_is_absolute() {
    if !mc_targets(AARCH64) {
        return;
    }
    let t = TestDir::new();
    mc(&t, AARCH64, "a", ".globl stext\nstext:\nldr w21, =__efistub_stext_offset\n", &[]);
    write(
        &t,
        "a.x",
        "__efistub_stext_offset = stext - _text;\nSECTIONS {\n  .text : {\n    _text = .;\n    *(.text)\n  }\n}\n",
    );
    lld_ok(&t, &["-pie", "a.o", "-T", "a.x", "-o", "out"]);
    let symbols = readelf(&t, &["-s"], "out");
    let row = symbols.lines().find(|line| line.ends_with(" __efistub_stext_offset")).expect("symbol");
    assert!(row.contains(" ABS "), "the difference is absolute: {row}");
    assert_eq!(symbol_value(&t, "out", "__efistub_stext_offset"), 0);
    let relocations = readelf(&t, &["-r"], "out");
    assert!(!relocations.contains("R_AARCH64"), "no dynamic relocation is needed:\n{relocations}");
    // The literal pool word after the LDR holds the value.
    let stext = symbol_value(&t, "out", "stext");
    assert_eq!(bytes_at(&t, "out", stext + 4, 4), [0, 0, 0, 0]);
}

/// LLD #43083: with an x86-64 `libfoo.so` in an earlier `-L` directory than
/// the AArch64 one, LLD failed with "test.o is incompatible with aarch64linux",
/// blaming the wrong file. GNU ld and gold skip the incompatible library; at
/// the least, an error must name the library, not the object.
#[test]
fn lld_43083_incompatible_library_in_search_path_is_named() {
    if !mc_targets(AARCH64) || !mc_targets("x86_64-linux-gnu") {
        return;
    }
    let t = TestDir::new();
    let foo = ".globl foo\n.type foo,%function\nfoo: ret\n";
    mc(&t, "x86_64-linux-gnu", "foo64", foo, &[]);
    mc(&t, AARCH64, "fooa", foo, &[]);
    std::fs::create_dir_all(t.path("host")).unwrap();
    std::fs::create_dir_all(t.path("sysroot")).unwrap();
    lld_ok(&t, &["-shared", "foo64.o", "-o", "host/libfoo.so"]);
    lld_ok(&t, &["-shared", "fooa.o", "-o", "sysroot/libfoo.so"]);
    mc(&t, AARCH64, "test", ".globl _start\n_start: bl foo\n", &[]);
    let out =
        lld(&t, &["-m", "aarch64linux", "-shared", "-L", "host", "-L", "sysroot", "test.o", "-lfoo", "-o", "out"]);
    if out.status.success() {
        return;
    }
    let message = stderr(&out);
    assert!(message.contains("host/libfoo.so"), "the error must name the incompatible library:\n{message}");
    assert!(!message.contains("test.o is incompatible"), "test.o is not the incompatible file:\n{message}");
}

/// LLD #66900: after relaxing `adrp`+`add` to `nop`+`adr`, `--emit-relocs`
/// still records R_AARCH64_ADR_PREL_PG_HI21 on the `nop` and
/// R_AARCH64_ADD_ABS_LO12_NC on the `adr`, so the relocations no longer
/// describe the instructions they sit on.
#[test]
#[ignore = "Bald shares LLD #66900: as ld.lld --emit-relocs keeps ADRP/ADD relocation types on the relaxed NOP/ADR"]
fn lld_66900_emitted_relocations_match_relaxed_instructions() {
    if !mc_targets(AARCH64) {
        return;
    }
    let t = TestDir::new();
    mc(
        &t,
        AARCH64,
        "a",
        ".rodata\nx:\n.word 10\n.text\n.global _start\n_start:\n  adrp x30, x\n  add x30, x30, :lo12:x\n\
         adrp x2, x\n  add x3, x2, :lo12:x\n",
        &[],
    );
    lld_ok(&t, &["a.o", "-o", "out", "--emit-relocs"]);
    let dump = tool(&t, "llvm-objdump", &["-dr", "out"]);
    let mut mnemonic = String::new();
    let mut relaxed = false;
    for line in dump.lines() {
        let columns: Vec<&str> = line.split_whitespace().collect();
        if let Some(kind) = columns.iter().find(|column| column.starts_with("R_AARCH64_")) {
            assert!(
                !(mnemonic == "nop" && *kind == "R_AARCH64_ADR_PREL_PG_HI21")
                    && !(mnemonic == "adr" && *kind == "R_AARCH64_ADD_ABS_LO12_NC"),
                "relocation {kind} on `{mnemonic}`:\n{dump}"
            );
        } else if columns.len() >= 3 && columns[0].ends_with(':') && columns[1].len() == 8 {
            mnemonic = columns[2].to_owned();
            relaxed |= mnemonic == "adr";
        }
    }
    assert!(relaxed, "the test expects the first pair to be relaxed:\n{dump}");
}

/// LLD #88082: `libA.so` needs unversioned `__sqrtl_finite`, which libm only
/// defines as a non-default version; `libfix.so` provides
/// `__wrap___sqrtl_finite` calling `__real___sqrtl_finite@GLIBC_2.17`. GNU
/// ld links the program with `--wrap=__sqrtl_finite
/// --no-allow-shlib-undefined`; LLD reports libA's reference as undefined.
#[test]
#[ignore = "Bald shares LLD #88082: as ld.lld it reports libA.so's __sqrtl_finite as undefined under --wrap"]
fn lld_88082_wrap_with_shared_library_reference_links() {
    if !mc_targets(AARCH64) {
        return;
    }
    let t = TestDir::new();
    mc(
        &t,
        AARCH64,
        "m",
        ".globl impl\n.symver impl, __sqrtl_finite@GLIBC_2.17\n.type impl,%function\nimpl: ret\n",
        &[],
    );
    write(&t, "m.ver", "GLIBC_2.17 { global: *; };\n");
    mc(&t, AARCH64, "a", ".globl usea\n.type usea,%function\nusea: bl __sqrtl_finite\n", &[]);
    mc(
        &t,
        AARCH64,
        "fix",
        ".symver __real___sqrtl_finite, __sqrtl_finite@GLIBC_2.17\n.globl __wrap___sqrtl_finite\n\
         .type __wrap___sqrtl_finite,%function\n__wrap___sqrtl_finite: b __real___sqrtl_finite\n",
        &[],
    );
    mc(&t, AARCH64, "main", ".globl _start\n_start: bl usea\n", &[]);
    lld_ok(&t, &["-shared", "m.o", "--version-script", "m.ver", "-soname", "libm.so.6", "-o", "libm.so"]);
    lld_ok(&t, &["-shared", "a.o", "-soname", "libA.so", "-o", "libA.so"]);
    lld_ok(&t, &["-shared", "fix.o", "libm.so", "-soname", "libfix.so", "-o", "libfix.so"]);
    lld_ok(
        &t,
        &[
            "main.o",
            "libA.so",
            "--wrap=__sqrtl_finite",
            "libfix.so",
            "libm.so",
            "--no-allow-shlib-undefined",
            "-o",
            "out",
        ],
    );
}

/// LLD #102490: with `-m aarch64linux`, a `-l` search that first finds a
/// host linker script declaring `OUTPUT_FORMAT(elf64-x86-64)` makes LLD fail.
/// GNU ld honours `-m`, skips the script written for another target and
/// keeps searching.
#[test]
#[ignore = "Bald shares LLD #102490: as ld.lld it rejects a -l script for another target instead of skipping it"]
fn lld_102490_explicit_emulation_skips_scripts_for_other_targets() {
    if !mc_targets(AARCH64) || !mc_targets("x86_64-linux-gnu") {
        return;
    }
    let t = TestDir::new();
    let foo = ".globl foo\n.type foo,%function\nfoo: ret\n";
    mc(&t, AARCH64, "foo", foo, &[]);
    mc(&t, "x86_64-linux-gnu", "foo64", foo, &[]);
    std::fs::create_dir_all(t.path("host")).unwrap();
    std::fs::create_dir_all(t.path("target")).unwrap();
    lld_ok(&t, &["-shared", "foo.o", "-soname", "libfoo.so", "-o", "target/libfoo.so"]);
    lld_ok(&t, &["-shared", "foo64.o", "-soname", "libfoo.so.6", "-o", "host/libfoo.so.6"]);
    write(&t, "host/libfoo.so", "OUTPUT_FORMAT(elf64-x86-64)\nGROUP ( host/libfoo.so.6 )\n");
    mc(&t, AARCH64, "test", ".globl _start\n_start: bl foo\n", &[]);
    lld_ok(&t, &["-m", "aarch64linux", "-shared", "-L", "host", "-L", "target", "test.o", "-lfoo", "-o", "out"]);
    assert!(readelf(&t, &["-d"], "out").contains("[libfoo.so]"));
}
