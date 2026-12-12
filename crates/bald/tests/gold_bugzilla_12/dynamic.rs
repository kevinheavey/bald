//! Dynamic linking: GOT and TLS relocations, PLT stubs, symbol versions,
//! section start/stop symbols and ICF in position-independent outputs.

use super::*;
use bald_test_support_host_tools::skip_unless;

/// Is the cross sysroot `path` installed? Prints a visible skip when not.
fn have_sysroot(path: &str) -> bool {
    let ok = std::path::Path::new(path).join("lib").exists();
    if !ok {
        eprintln!("skipping: no {path} sysroot");
    }
    ok
}

/// Gold PR 21444: linking a SPARC PIE whose code reaches a *local* TLS
/// variable through the general-dynamic model hit an internal error in
/// relocate_tls (scan and relocate disagreed on whether local-exec
/// applies). The PIE must link and read and write the variable.
#[test]
fn pr_21444_sparc_pie_local_tls_general_dynamic() {
    let Some(f) = Fixture::new(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) else { return };
    let sysroot = "/usr/sparc64-linux-gnu";
    skip_unless!(have_sysroot(sysroot));
    f.cc(
        "sparc64-linux-gnu-gcc",
        "a.c",
        "static __thread int tl = 41;\n__thread int gl = 1;\n\
         int *ptl(void) { return &tl; }\nint *pgl(void) { return &gl; }\n\
         int main(void) { ++*ptl(); return *ptl() == 42 && *pgl() == 1 ? 0 : 1; }\n",
        &["-fPIC", "-O0"],
    );
    let relocs = f.readelf(&["-r"], "a.o");
    assert!(relocs.contains("R_SPARC_TLS_GD_HI"), "{relocs}");
    f.driver_link_ok("sparc64-linux-gnu-gcc", &["-pie", "-Wl,-z,relro", "-Wl,-z,now", "a.o", "-o", "a"]);
    let out = f.qemu("qemu-sparc64-static", sysroot, "a");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
}

/// Gold PR 21453: with `-fno-plt` the calls go through `call *foo@GOT`
/// (R_386_GOT32X), which gold's --icf=safe took for address-taking, so it
/// folded nothing. Functions that are only called must fold; a function
/// whose address is taken must keep its own address.
#[test]
fn pr_21453_safe_icf_folds_functions_called_through_got() {
    let Some(f) = Fixture::native(&["clang"]) else { return };
    skip_unless!(bald_test_support_base::i386::toolchain("clang"));
    let flags = ["-m32", "-fPIE", "-fno-plt", "-ffunction-sections", "-O1"];
    f.cc(
        "clang",
        "x.c",
        "extern int foo_normal(void);\nextern int foo_default(void);\nextern int foo_glob(void);\n\
         extern int bar_glob(void);\nint (*volatile p)(void);\n\
         int main()\n{\n  p = foo_glob;\n  bar_glob ();\n  foo_normal();\n  foo_default();\n  \
         return p() == 2 && p != bar_glob ? 0 : 1;\n}\n",
        &flags,
    );
    f.cc(
        "clang",
        "y.c",
        "int foo_normal(void) { return 1; }\nint foo_default(void) { return 1; }\n\
         int foo_glob(void) { return 2; }\nint bar_glob(void) { return 2; }\n",
        &flags,
    );
    let relocs = f.readelf(&["-r"], "x.o");
    assert!(relocs.contains("R_386_GOT32X"), "{relocs}");
    f.driver_link_ok("clang", &["-m32", "-pie", "-Wl,--icf=safe", "x.o", "y.o", "-o", "x"]);
    let normal = f.symbol("x", "foo_normal").expect("no foo_normal");
    // A folded twin may keep its own symbol (at the kept copy) or lose it.
    let default = f.symbol("x", "foo_default").unwrap_or(normal);
    assert_eq!(default, normal, "foo_normal and foo_default were not folded");
    assert_ne!(f.symbol("x", "foo_glob"), f.symbol("x", "bar_glob"), "address-taken foo_glob was folded");
    assert_eq!(f.exec("x").status.code(), Some(0));
}

/// Gold PR 21503: gold gave its ppc64 linker stubs no symbols (GNU ld
/// defines `*.plt_call.*` and the like), leaving profiler samples in
/// stubs unattributed; the fix added --emit-stub-syms. With that option
/// the PLT call stub `main` branches to must carry a symbol naming `puts`.
#[test]
fn pr_21503_ppc64_plt_call_stub_has_a_symbol() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc", "powerpc64le-linux-gnu-objdump"]) else { return };
    f.cc(
        "powerpc64le-linux-gnu-gcc",
        "m.c",
        "int puts(const char *);\nint main(void) { puts(\"hi\"); return 0; }\n",
        &["-O1"],
    );
    f.driver_link_ok("powerpc64le-linux-gnu-gcc", &["-Wl,--emit-stub-syms", "m.o", "-o", "m"]);
    let disassembly = f.stdout("powerpc64le-linux-gnu-objdump", &["-d", "--no-show-raw-insn", "m"]);
    let main = disassembly.split("<main>:").nth(1).expect("no main");
    let target = main
        .lines()
        .skip(1)
        .take_while(|line| !line.trim().is_empty())
        .find_map(|line| {
            let (_, rest) = line.split_once("\tbl ")?;
            u64::from_str_radix(rest.split_whitespace().next()?, 16).ok()
        })
        .expect("main makes no call");
    let symbols = f.readelf(&["-s"], "m");
    let named = symbols.lines().any(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        fields.len() >= 8
            && u64::from_str_radix(fields[1], 16) == Ok(target)
            && fields[7].contains("puts")
            && fields[6] != "UND"
    });
    assert!(named, "no symbol names the stub at {target:#x}:\n{symbols}");
}

/// Gold PR 21712: an i386 PIE with Qt's `.long qt_version_tag@GOT` data
/// word (R_386_GOT32 with no base register) failed with "unexpected reloc
/// 3 ... without base register". The link must succeed and the word must
/// hold the GOT entry's offset from `_GLOBAL_OFFSET_TABLE_`.
#[test]
fn pr_21712_i386_pie_got32_data_word() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    skip_unless!(bald_test_support_base::i386::toolchain("gcc"));
    f.write("lib.c", "int qt_version_tag = 5;\n");
    f.driver_link_ok("gcc", &["-m32", "-fPIC", "-shared", "lib.c", "-o", "libq.so"]);
    f.cc(
        "gcc",
        "m.c",
        "extern int qt_version_tag;\n__asm__(\".section .qtversion, \\\"aG\\\", @progbits, qt_version_tag, comdat\\n\"\n\
         \".align 4\\n.long qt_version_tag@GOT\\n.long 0x50900\\n.previous\");\n\
         int main(void) { return 0; }\n",
        &["-m32", "-fPIE"],
    );
    assert!(f.readelf(&["-r"], "m.o").contains("R_386_GOT32 "));
    f.driver_link_ok("gcc", &["-m32", "-pie", "m.o", "-L.", "-lq", "-Wl,-rpath,.", "-o", "m"]);
    let got = f.symbol("m", "_GLOBAL_OFFSET_TABLE_").expect("no _GLOBAL_OFFSET_TABLE_");
    let slot = f
        .readelf(&["-r"], "m")
        .lines()
        .find(|line| line.contains("R_386_GLOB_DAT") && line.contains("qt_version_tag"))
        .and_then(|line| u64::from_str_radix(line.split_whitespace().next()?, 16).ok())
        .expect("no GOT entry for qt_version_tag");
    let bytes = f.section_bytes("m", ".qtversion");
    let word = i32::from_le_bytes(bytes[..4].try_into().unwrap());
    assert_eq!(got.wrapping_add_signed(word as i64), slot, "GOT32 word {word:#x} is not G + A - GOT");
    assert_eq!(f.exec("m").status.code(), Some(0));
}

/// Gold PR 22011: glibc's test-matherr (`.symver matherr,matherr@GLIBC_2.2.5`
/// defining the hook and `.symver _LIB_VERSION,_LIB_VERSION@GLIBC_2.2.5`
/// referencing a non-default versioned variable) failed with gold: libm
/// did not see the program's settings. With a library modelled on libm the
/// library must see the program's variable store and call its hook.
#[test]
fn pr_22011_program_overrides_non_default_versioned_symbols() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("v.map", "V1 { global: mode; hook; check; };\n");
    f.write(
        "lib.c",
        "int mode_impl = 0;\n__asm__(\".symver mode_impl,mode@V1\");\n\
         int hook_impl(void) { return 0; }\n__asm__(\".symver hook_impl,hook@V1\");\n\
         extern int mode;\n__asm__(\".symver mode,mode@V1\");\n\
         extern int hook(void);\n__asm__(\".symver hook,hook@V1\");\n\
         int check(void) { return mode == 1 ? hook() : -1; }\n",
    );
    f.driver_link_ok("gcc", &["-fPIC", "-shared", "-O1", "lib.c", "-Wl,--version-script=v.map", "-o", "libm3.so"]);
    f.cc(
        "gcc",
        "p.c",
        "extern int mode;\n__asm__(\".symver mode,mode@V1\");\n__asm__(\".symver hook,hook@V1\");\n\
         int check(void);\nint hook(void) { return 42; }\n\
         int main(void) { mode = 1; return check() == 42 ? 0 : 1; }\n",
        &["-O1"],
    );
    f.driver_link_ok("gcc", &["p.o", "-L.", "-lm3", "-Wl,-rpath,.", "-o", "p"]);
    let out = f.exec("p");
    assert_eq!(out.status.code(), Some(0), "the library did not see the program's mode/hook");
}

/// Gold PR 22221: gold lacked GNU ld's --no-dynamic-linker for static
/// PIEs. With it a PIE must have no PT_INTERP (but keep its dynamic
/// section) and start without a program interpreter.
#[test]
fn pr_22221_no_dynamic_linker_omits_interp() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        ".text\n.globl _start\n_start:\n lea x(%rip), %rax\n mov $60, %eax\n xor %edi, %edi\n syscall\n\
         .data\nx: .quad x\n",
    );
    f.gold_ok(&["-pie", "--no-dynamic-linker", "a.o", "-o", "a"]);
    let segments = f.segments("a");
    assert!(!segments.iter().any(|s| s.0 == "INTERP"), "{segments:?}");
    assert!(segments.iter().any(|s| s.0 == "DYNAMIC"), "{segments:?}");
    assert!(f.section("a", ".interp").is_none());
    assert_eq!(f.exec("a").status.code(), Some(0));
}

/// Gold PR 22291: a (non-PIE) program and a shared library both using
/// `__start___verbose`/`__stop___verbose` for their own `__verbose`
/// section: gold bound the program's references to the library's
/// symbols, leaving unresolvable R_X86_64_32/COPY relocations. Each module
/// must see its own section.
#[test]
fn pr_22291_start_stop_symbols_are_per_module() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write(
        "lib.c",
        "extern int __start___verbose[], __stop___verbose[];\nint test(void) {\n\
         \tstatic int my_var __attribute__((section(\"__verbose\"))) = 3;\n\
         \tif (__start___verbose == __stop___verbose || my_var != 3) return -1;\n\
         \treturn *((int *) __start___verbose);\n}\n",
    );
    f.driver_link_ok("gcc", &["-g", "-O2", "-shared", "-fPIC", "lib.c", "-o", "lib_conftest.so"]);
    f.cc(
        "gcc",
        "conftest.c",
        "#include <stdio.h>\nextern int __start___verbose[], __stop___verbose[];\nint test(void);\n\
         int main ()\n{\n\tstatic int my_var __attribute__((section(\"__verbose\"))) = 5;\n\
         \tif (__start___verbose == __stop___verbose) return 2;\n\
         \tprintf(\"%d %d %d\\n\", my_var, *__start___verbose, test());\n\treturn 0;\n}\n",
        &["-fno-pic"],
    );
    f.driver_link_ok("gcc", &["-no-pie", "conftest.o", "-L.", "-l_conftest", "-Wl,-rpath,.", "-o", "conftest"]);
    let out = f.exec("conftest");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out).trim(), "5 5 3");
}
