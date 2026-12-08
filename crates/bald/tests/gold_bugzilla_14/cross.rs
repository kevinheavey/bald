//! AArch64, Arm, SPARC64 and PowerPC64 reproducers (cross toolchains, qemu).

use super::*;

const AARCH64_SYSROOT: &str = "/usr/aarch64-linux-gnu";

/// Gold PR 23870: `movz/movk #:abs_g3:bar ... #:abs_g0_nc:bar` in a non-PIE
/// executable, with `bar` a function in a shared library, left the address
/// 0 because gold did not create a canonical PLT entry for the
/// R_AARCH64_MOVW_UABS_G* relocations (glibc's start.S loads `main` this
/// way). The materialised address must be callable (gold's
/// aarch64_pr23870 test).
#[test]
fn pr_23870_aarch64_movw_abs_address_of_shared_function() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else { return };
    let cc = "aarch64-linux-gnu-gcc";
    f.cc(cc, "bar.c", "int bar (void);\n\nint bar ()\n{\n  return 0x55;\n}\n", &["-fPIC"]);
    f.run_ok(cc, &["-shared", "-o", "libbar.so", "bar.o"]);
    f.cc(
        cc,
        "foo.c",
        "int foo (int (*bar)(void));\n\nint foo (int (*bar)(void))\n{\n  return bar() == 0x55 ? 0 : 1;\n}\n",
        &[],
    );
    f.write(
        "main.S",
        "\t.text\n\t.globl main\n\t.type main,#function\nmain:\n\
         \tstp\tx29, x30, [sp,#-16]!\n\tmov\tx29, sp\n\
         \tmovz\tx0, #:abs_g3:bar\n\tmovk\tx0, #:abs_g2_nc:bar\n\
         \tmovk\tx0, #:abs_g1_nc:bar\n\tmovk\tx0, #:abs_g0_nc:bar\n\
         \tadd     x0, x0, #0x0\n\tbl      foo\n\tldp     x29, x30, [sp],#16\n\tret\n",
    );
    f.run_ok(cc, &["-c", "main.S", "-o", "main.o"]);
    f.driver_link_ok(cc, &["-no-pie", "foo.o", "main.o", "-L.", "-lbar", "-Wl,-rpath,.", "-o", "pr23870"]);
    let out = f.qemu("qemu-aarch64-static", AARCH64_SYSROOT, "pr23870");
    assert_eq!(out.status.code(), Some(0), "{:?} {}", out.status, stderr(&out));
}

/// Gold PR 24479: gold rejects the local-exec TLS relocations
/// R_AARCH64_TLSLE_ADD_TPREL_HI12/LO12_NC in a `-shared -z notext` link
/// ("unsupported TLSLE reloc 549 in shared code") that GNU ld accepts and
/// resolves as for an executable (usable by a library loaded at startup);
/// gold's maintainer agreed gold should allow them. The library must link
/// and work.
#[test]
#[ignore = "Bald follows LLD here: ld.lld 18 also rejects R_AARCH64_TLSLE_* in -shared links; only ld.bfd accepts them (gold PR 24479)"]
fn pr_24479_aarch64_tlsle_in_shared_library() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else { return };
    let cc = "aarch64-linux-gnu-gcc";
    f.cc(cc, "tls.c", "__thread int v = 7;\nint getv(void) { return v; }\n", &["-O2", "-ftls-model=local-exec"]);
    f.gold_ok(&["-shared", "-z", "notext", "tls.o", "-o", "libtls.so"]);
    f.cc(cc, "m.c", "int getv(void);\nint main(void) { return getv() == 7 ? 0 : 1; }\n", &[]);
    f.run_ok(cc, &["m.o", "-L.", "-ltls", "-Wl,-rpath,.", "-o", "m"]);
    let out = f.qemu("qemu-aarch64-static", AARCH64_SYSROOT, "m");
    assert_eq!(out.status.code(), Some(0), "{:?} {}", out.status, stderr(&out));
}

/// Gold PR 24642: for Armv8 objects gold's `may_use_v5t_interworking` was
/// false, so a Thumb call to a PLT entry went through a v4t `bx pc` stub
/// instead of a direct `blx`. Armv8 has BLX; the call must use it.
#[test]
fn pr_24642_armv8_thumb_call_to_plt_uses_blx() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-gcc", "arm-linux-gnueabihf-objdump"]) else { return };
    let cc = "arm-linux-gnueabihf-gcc";
    f.write("call.c", "extern void func1(void);\n\nvoid func2(void) {\n    func1();\n}\n");
    f.driver_link_ok(cc, &["call.c", "-mthumb", "-march=armv8-a+simd", "-fpic", "-shared", "-o", "call.so"]);
    let text = f.stdout("arm-linux-gnueabihf-objdump", &["-d", "--no-show-raw-insn", "call.so"]);
    let body: Vec<&str> =
        text.split("<func2>:").nth(1).expect("func2").lines().skip(1).take_while(|l| !l.trim().is_empty()).collect();
    assert!(body.iter().any(|l| l.contains("blx")), "func2 must call with blx:\n{}", body.join("\n"));
    assert!(!body.iter().any(|l| l.contains("bx\tpc")), "v4t stub in func2:\n{}", body.join("\n"));
}

/// Gold PR 23892: a second `-r` link of a SPARC64 object declaring a global
/// register variable (`register long a asm("g6")`, an STT_REGISTER symbol
/// whose value is the register number) failed with "only registers %g[2367]
/// can be declared using STT_REGISTER": the first `-r` had renumbered the
/// register to %g4. Partial links must keep the register number.
#[test]
fn pr_23892_sparc64_register_symbol_survives_partial_links() {
    let Some(f) = Fixture::new(&["sparc64-linux-gnu-gcc"]) else { return };
    f.cc("sparc64-linux-gnu-gcc", "bug.c", "register long a asm(\"g6\");\nlong get(void) { return a; }\n", &["-Wall"]);
    f.gold_ok(&["-m", "elf64_sparc", "-r", "-o", "bug1.o", "bug.o"]);
    f.gold_ok(&["-m", "elf64_sparc", "-r", "-o", "bug2.o", "bug1.o"]);
    for file in ["bug1.o", "bug2.o"] {
        let symbols = f.readelf(&["-s"], file);
        let line = symbols
            .lines()
            .find(|l| l.split_whitespace().nth(7) == Some("a"))
            .unwrap_or_else(|| panic!("{file}: no symbol a\n{symbols}"));
        let fields: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(fields[3], "REGISTER", "{file}: {line}");
        assert_eq!(u64::from_str_radix(fields[1], 16).unwrap(), 6, "{file}: %g6 must stay %g6: {line}");
    }
}

/// Gold PR 23969 (closed WONTFIX): on PowerPC64 ELFv1, `--defsym bar=foo`
/// made a call to `bar` branch to `foo`'s function descriptor in `.opd`
/// instead of its code, so gold's plugin_test_defsym segfaulted. The call
/// must reach `foo`'s entry point. (Bald's gold personality refuses ELFv1
/// links, so this links with Bald as `ld.bfd`.)
#[test]
fn pr_23969_ppc64_elfv1_call_to_defsym_alias() {
    let Some(f) = Fixture::new(&["powerpc64-linux-gnu-gcc", "qemu-ppc64-static"]) else { return };
    let cc = "powerpc64-linux-gnu-gcc";
    f.cc(
        cc,
        "d.c",
        "int foo(void);\n__attribute__((noinline)) int foo(void) { return 42; }\n\
         int bar(void);\nint main(void) { return bar(); }\n",
        &["-O2", "-mabi=elfv1"],
    );
    f.driver_link_bfd_ok(cc, &["-O2", "d.o", "-Wl,--defsym,bar=foo", "-o", "test_defsym"]);
    let out = f.qemu("qemu-ppc64-static", "/usr/powerpc64-linux-gnu", "test_defsym");
    assert_eq!(out.status.code(), Some(42), "{:?} {}", out.status, stderr(&out));
}
