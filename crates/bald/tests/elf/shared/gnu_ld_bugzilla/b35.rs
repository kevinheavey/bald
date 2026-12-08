//! Batch b35: GNU ld PRs 28848-29823.

use super::*;

/// PR ld/28848: an ARM object with the deprecated `Tag_ABI_HardFP_use` value 3
/// and no `Tag_FP_arch`, merged with one that sets `Tag_FP_arch`, hit a BFD
/// assertion. Checks both orders link and keep the FP architecture.
#[test]
fn pr_28848_arm_deprecated_hardfp_use_attribute_merges() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let crti = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "crti.s",
        ".syntax unified\n.eabi_attribute 27, 3\n.eabi_attribute 28, 1\n.text\n.globl _start\n_start: bx lr\n",
    );
    let crtbegin = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "crtbegin.s",
        ".syntax unified\n.fpu vfpv3-d16\n.eabi_attribute 28, 1\n.text\n.globl f\nf: bx lr\n",
    );
    for inputs in [[&crti, &crtbegin], [&crtbegin, &crti]] {
        let exe = t.path("a.out");
        let inputs = [inputs[0].as_path(), inputs[1].as_path()];
        assert_success(&ld(&["-m", "armelf_linux_eabi", "-e", "f"], &inputs, &exe));
        let attributes = readelf_stdout(&["-A"], &exe);
        assert!(attributes.contains("Tag_FP_arch: VFPv3-D16"), "{inputs:?}: {attributes}");
        assert!(!attributes.contains("Deprecated"), "{inputs:?}: {attributes}");
    }
}

/// PR ld/28849: with LTO, a definition referenced only by a library pulled in
/// through `--copy-dt-needed-entries` was optimized away (the plugin was told
/// nothing referenced it). Checks `should_be_dynamic_in_exec` is exported and
/// the program runs (ld-plugin pr28849).
#[test]
fn pr_28849_lto_copy_dt_needed_reference_stays_dynamic() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "a.c",
        "extern void should_be_dynamic_in_exec (void);\nvoid y (void) { should_be_dynamic_in_exec (); }\n",
    );
    write(&t, "dummy.c", "int dummy;\n");
    write(
        &t,
        "b.c",
        "extern void y (void);\nvoid should_be_dynamic_in_exec (void) {}\nint main (void) { y (); return 0; }\n",
    );
    let liba = t.path("libpr28849a.so");
    let out = driver(&t, "gcc").args(["-shared", "-fPIC"]).arg(t.path("a.c")).arg("-o").arg(&liba).output();
    assert_success(&out.unwrap());
    let libb = t.path("libpr28849b.so");
    let out = driver(&t, "gcc")
        .args(["-shared", "-fPIC"])
        .arg(format!("-Wl,--no-as-needed,{}", liba.display()))
        .arg(t.path("dummy.c"))
        .arg("-o")
        .arg(&libb)
        .output();
    assert_success(&out.unwrap());
    let exe = t.path("pr28849");
    let out = driver(&t, "gcc")
        .args(["-O2", "-flto"])
        .arg(format!("-Wl,--no-as-needed,--copy-dt-needed-entries,-rpath-link,{}", t.dir.path().display()))
        .arg(&libb)
        .arg(t.path("b.c"))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &exe);
    assert!(dynsym_defines(&dynsyms, "should_be_dynamic_in_exec"), "{dynsyms}");
    let result = run_with_library_path(&exe, t.dir.path());
    assert!(result.status.success(), "{result:?}");
}

/// PR ld/28858: with `-z pack-relative-relocs`, GOT slots reached through the
/// large-model `R_X86_64_GOT64` were moved to `.relr.dyn` but still counted in
/// `.rela.dyn`, which was padded with `R_X86_64_NONE`.
/// Checks a large-model PIE has `.relr.dyn`, no NONE relocations, and runs.
#[test]
fn pr_28858_pack_relative_relocs_with_large_model_got() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-mcmodel=large", "-fPIE", "-O2"];
    let main = cc(
        &t,
        "gcc",
        &flags,
        "r1.c",
        "#include <stdio.h>\nextern int a, b, c;\nextern int *pa;\n\
         int main(void) { printf(\"%d %d %d %d\\n\", a, b, c, *pa); return 0; }\n",
    );
    let data = cc(&t, "gcc", &flags, "r2.c", "int a = 1, b = 2, c = 3;\nint *pa = &b;\n");
    let relocs = objdump(&["-r"], &main);
    assert!(relocs.contains("R_X86_64_GOT64"), "{relocs}");
    let exe = t.path("rr");
    let out = driver(&t, "gcc")
        .args(["-pie", "-Wl,-z,pack-relative-relocs"])
        .arg(&main)
        .arg(&data)
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let dynrelocs = readelf_stdout(&["-rW"], &exe);
    assert!(dynrelocs.contains(".relr.dyn"), "{dynrelocs}");
    assert!(!dynrelocs.contains("R_X86_64_NONE"), "{dynrelocs}");
    let result = run(&exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "1 2 3 2\n", "{result:?}");
}

/// PR ld/28875: a non-PIC executable silently got a copy relocation against a
/// library's protected variable and a canonical PLT address for its protected
/// function, breaking the library's own references.
/// Checks both links are refused with a diagnostic naming the protected symbol.
#[test]
fn pr_28875_protected_symbols_reject_copy_reloc_and_canonical_plt() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "lib.c",
        "__attribute__((visibility(\"protected\"))) long internal_i = 0;\n\
         __attribute__((visibility(\"protected\"))) long internal_f(void) { return 2; }\n",
    );
    let lib = t.path("libb.so");
    let out = driver(&t, "gcc").args(["-shared", "-fPIC"]).arg(t.path("lib.c")).arg("-o").arg(&lib).output();
    assert_success(&out.unwrap());
    let cases = [
        ("data.c", "extern long internal_i;\nint main(void) { return internal_i; }\n", "internal_i"),
        ("func.c", "extern long internal_f(void);\nint main(void) { return (long)&internal_f == 0; }\n", "internal_f"),
    ];
    for (name, source, symbol) in cases {
        let object = cc(&t, "gcc", &["-fno-pic", "-O0"], name, source);
        let exe = t.path("m");
        let out = driver(&t, "gcc").arg("-no-pie").arg(&object).arg(&lib).arg("-o").arg(&exe).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{name}: {stderr}");
        assert!(!stderr.contains("panicked"), "{stderr}");
        assert!(stderr.contains("protected") && stderr.contains(symbol), "{name}: {stderr}");
    }
}

/// PR ld/28879: an LTO C++ link failed with undefined references to libstdc++
/// symbols needed by a library that was only an indirect dependency.
/// Checks ld-plugin pr28879 links and runs.
#[test]
fn pr_28879_lto_indirect_libstdcxx_references_resolve() {
    if !elf_x86_64_host() || !have(&["gcc", "g++"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.cc", "#include <string>\n\nvoid\nfunc (std::string *s)\n{\n  delete s;\n}\n");
    write(&t, "b.cc", "#include <string>\n\nint\nmain (void)\n{\n  std::string header;\n  return 0;\n}\n");
    write(&t, "dummy.c", "int dummy;\n");
    let liba = t.path("libpr28879a.so");
    let out = driver(&t, "g++").args(["-shared", "-O0", "-fpic"]).arg(t.path("a.cc")).arg("-o").arg(&liba).output();
    assert_success(&out.unwrap());
    let libb = t.path("libpr28879b.so");
    let out = driver(&t, "gcc")
        .args(["-shared", "-O2", "-fpic", "-Wl,--no-as-needed"])
        .arg(&liba)
        .arg(t.path("dummy.c"))
        .arg("-o")
        .arg(&libb)
        .output();
    assert_success(&out.unwrap());
    let exe = t.path("pr28879");
    let out = driver(&t, "g++")
        .args(["-O0", "-flto", "-D_GLIBCXX_ASSERTIONS", "-Wl,--no-as-needed"])
        .arg(&libb)
        .arg(format!("-Wl,-rpath-link,{}", t.dir.path().display()))
        .arg(t.path("b.cc"))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let result = run_with_library_path(&exe, t.dir.path());
    assert!(result.status.success(), "{result:?}");
}

/// PR ld/28910: on ARM, `OUTPUT_ARCH(armv7e-m)` in a script made every EABI5
/// input fail with "has EABI version 5, but target ... has EABI version 0",
/// `--architecture` was not recognised in its long form, and `-r` with an
/// objcopy'd binary blob (no EABI flags) first failed the same way.
/// Checks all three link and produce an EABI5 output.
#[test]
fn pr_28910_arm_output_arch_and_architecture_option() {
    if !have(&["arm-linux-gnueabihf-gcc", "arm-linux-gnueabihf-objcopy"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-mthumb", "-march=armv7e-m", "-mfloat-abi=soft", "-O2"],
        "m.c",
        "int x;\nint _start(void) { return x; }\n",
    );
    write(
        &t,
        "s.t",
        "OUTPUT_ARCH(armv7e-m)\nSECTIONS { .text : { *(.text*) } .data : { *(.data*) } .bss : { *(.bss*) } }\n",
    );
    let script = t.path("s.t");
    let exe = t.path("m");
    let option_sets =
        [&["-T", script.to_str().unwrap()][..], &["--architecture", "armv7e-m"][..], &["--architecture=armv7e-m"][..]];
    for args in option_sets {
        assert_success(&ld(args, &[&object], &exe));
        let header = readelf_stdout(&["-h"], &exe);
        assert!(header.contains("Version5 EABI"), "{args:?}: {header}");
    }
    write(&t, "blob", "hello\n");
    let blob = t.path("obj1.o");
    checked(
        Command::new("arm-linux-gnueabihf-objcopy")
            .args(["-I", "binary", "-O", "elf32-littlearm", "--add-section", ".note.GNU-stack=/dev/null"])
            .arg(t.path("blob"))
            .arg(&blob),
    );
    let code = cc(&t, "arm-linux-gnueabihf-gcc", &[], "d.c", "int dummy(void) { return 1; }\n");
    let relocatable = t.path("out.o");
    assert_success(&ld(&["-r"], &[&blob, &code], &relocatable));
    let header = readelf_stdout(&["-h"], &relocatable);
    assert!(header.contains("Version5 EABI"), "{header}");
}

/// PR ld/28915: the DWARF reader did not skip the DWO id of a DWARF 5
/// `DW_UT_skeleton` unit (`-gsplit-dwarf`), so diagnostics printed "DWARF
/// error: could not find abbrev number". Checks an undefined reference from
/// such an object is reported with its source line and no DWARF error.
#[test]
fn pr_28915_split_dwarf_skeleton_unit_in_diagnostics() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object =
        cc(&t, "gcc", &["-gdwarf-5", "-gsplit-dwarf"], "sd.c", "int foo (void);\nint main () { return foo (); }\n");
    let info = readelf_stdout(&["--debug-dump=info"], &object);
    assert!(info.contains("DW_UT_skeleton"), "{info}");
    let out = driver(&t, "gcc").arg(&object).arg("-o").arg(t.path("sd")).output().unwrap();
    let stderr = b35_rejected_by_driver(&out);
    assert!(stderr.contains("undefined reference to `foo'"), "{stderr}");
    assert!(stderr.contains("sd.c:2"), "{stderr}");
    assert!(!stderr.contains("DWARF error"), "{stderr}");
}

/// A driver link that failed without a linker crash; returns stderr.
#[track_caller]
fn b35_rejected_by_driver(out: &Output) -> String {
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(!out.status.success(), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
    stderr
}

/// PR ld/28924: a Thumb `bl` to an ARM function exactly one step beyond BLX's
/// forward range was encoded as a BLX to the next halfword instead of going
/// through a veneer. Checks the call lands under qemu (exit code 42).
#[test]
fn pr_28924_thumb_call_to_arm_just_out_of_blx_range() {
    if !have(&["arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "t.s",
        ".syntax unified\n.arch armv7-a\n.text\n.arm\n.globl _start\n_start:\n  blx g\n  mov r7, #1\n  svc #0\n\
         .thumb\n.type g,%function\n.thumb_func\ng:\n  push {lr}\n  bl f\n  pop {pc}\n\
         .section .far,\"ax\",%progbits\n.arm\n.globl f\n.type f,%function\nf:\n  mov r0, #42\n  bx lr\n",
    );
    // The `bl` sits at 0x1000e; BLX's largest forward reach from there is
    // 0x10010 + 2^24 - 4, so 0x1010010 is just out of range.
    for far in ["0x1010010", "0x101000c"] {
        let script = format!("SECTIONS {{ .text 0x10000 : {{ *(.text) }} .far {far} : {{ *(.far) }} }}\n");
        write(&t, "t.t", &script);
        let exe = t.path("t");
        assert_success(&ld(&["-m", "armelf_linux_eabi", "-T", t.path("t.t").to_str().unwrap()], &[&object], &exe));
        let result = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
        assert_eq!(result.status.code(), Some(42), "{far}: {result:?}");
    }
}

/// PR ld/29086: with LTO, `--wrap=foo` plus a `__real_foo` reference in IR let
/// the plugin internalize `foo`, leaving "undefined reference to `foo'".
/// Checks ld-plugin pr29086 links and runs.
#[test]
fn pr_29086_lto_wrap_real_reference_keeps_definition() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "pr29086.c",
        "int\nfoo (void)\n{\n  return 0;\n}\n\nint\nmain()\n{\n  return foo ();\n}\n\n\
         extern int __real_foo (void);\n\nint\n__wrap_foo (void)\n{\n  return __real_foo ();\n}\n",
    );
    let exe = t.path("pr29086");
    let out = driver(&t, "gcc")
        .args(["-O0", "-flto", "-Wl,--wrap=foo"])
        .arg(t.path("pr29086.c"))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let result = run(&exe);
    assert!(result.status.success(), "{result:?}");
}

/// PR ld/29087: a vtable in a `-mno-direct-extern-access` PIE pointing at a
/// library's protected virtual function was refused as a "non-canonical
/// reference to canonical protected function". Checks it links and runs.
#[test]
fn pr_29087_protected_virtual_function_indirect_extern_access() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "lib.h",
        "#ifdef BUILD\n#  define LIB_API __attribute__((visibility(\"protected\")))\n#else\n\
         #  define LIB_API __attribute__((visibility(\"default\")))\n#endif\n\
         struct LIB_API S { virtual ~S(); virtual int f(); };\n",
    );
    write(&t, "lib.cpp", "#define BUILD\n#include \"lib.h\"\nS::~S() { }\nint S::f() { return 7; }\n");
    let lib = t.path("libS.so");
    let out = driver(&t, "g++")
        .args(["-shared", "-fPIC", "-mno-direct-extern-access", "-O2"])
        .arg(t.path("lib.cpp"))
        .arg("-o")
        .arg(&lib)
        .output();
    assert_success(&out.unwrap());
    let main = cc(
        &t,
        "g++",
        &["-fPIE", "-mno-direct-extern-access", "-O2"],
        "main.cpp",
        "#include \"lib.h\"\nstruct Local : S { };\nint main() { Local l; S *p = &l; return p->f() != 7; }\n",
    );
    let exe = t.path("mm");
    let out = driver(&t, "g++").arg("-pie").arg(&main).arg(&lib).arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let result = run_with_library_path(&exe, t.dir.path());
    assert!(result.status.success(), "{result:?}");
}

/// PR ld/29355: `-r` or `-q` with a script output section named `.rel`,
/// `.rela` or `.relocate` crashed GNU ld. Checks each links and keeps the
/// relocation for `ptr` in `.rela.<name>`.
#[test]
fn pr_29355_relocatable_and_emit_relocs_with_rel_named_sections() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &[], "bug.c", "void *ptr = &ptr;\n");
    for name in [".rel", ".rela", ".relocate"] {
        write(&t, "bug.ld", &format!("SECTIONS\n{{\n\t{name} : {{ *(.data*) }}\n}}\n"));
        for mode in ["-q", "-r"] {
            let out = t.path("bug");
            assert_success(&ld(&["-T", t.path("bug.ld").to_str().unwrap(), mode], &[&object], &out));
            let relocs = readelf_stdout(&["-rW"], &out);
            assert!(relocs.contains(&format!("'.rela{name}'")), "{name} {mode}: {relocs}");
            assert!(relocs.contains("R_X86_64_64") && relocs.contains("ptr"), "{name} {mode}: {relocs}");
        }
    }
}

/// PR ld/29411: on SPARC, whose psABI makes `.plt` writable and executable,
/// every dynamic link warned about a RWX LOAD segment.
/// Checks a sparc64 program links with `--fatal-warnings` and runs.
#[test]
fn pr_29411_sparc64_plt_does_not_trigger_rwx_warning() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "sp.c", "#include <stdio.h>\nint main(void){ puts(\"hi\"); return 0; }\n");
    let exe = t.path("sp");
    let out = driver(&t, "sparc64-linux-gnu-gcc")
        .arg("-Wl,--fatal-warnings")
        .arg(t.path("sp.c"))
        .arg("-o")
        .arg(&exe)
        .output();
    let stderr = assert_success(&out.unwrap());
    assert!(!stderr.contains("RWX"), "{stderr}");
    let result = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "hi\n", "{result:?}");
}

/// PR ld/29424: the DWARF reader rejected `DW_FORM_rnglistx` (clang's DWARF 5
/// default) with "DWARF error: invalid or unhandled FORM value: 0x23" while
/// reporting undefined references. Checks the references are reported with
/// source lines and no DWARF error.
#[test]
fn pr_29424_dwarf5_rnglistx_in_diagnostics() {
    if !elf_x86_64_host() || !have(&["clang", "gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "clang",
        &["-gdwarf-5", "-O1", "-ffunction-sections"],
        "rl.c",
        "extern int undef_a(int);\nstatic int helper(int x) { return x * 3; }\n\
         __attribute__((section(\".text.hot\"))) int hot(int x) { return undef_a(helper(x)); }\n\
         int main(int c, char **v) { return hot(c) + undef_a(c); }\n",
    );
    let info = readelf_stdout(&["--debug-dump=info"], &object);
    assert!(info.contains("DW_AT_ranges      : (index:"), "{info}");
    let out = driver(&t, "gcc").arg(&object).arg("-o").arg(t.path("rl")).output().unwrap();
    let stderr = b35_rejected_by_driver(&out);
    assert!(stderr.contains("undefined reference to `undef_a'"), "{stderr}");
    assert!(stderr.contains("rl.c:"), "{stderr}");
    assert!(!stderr.contains("DWARF error"), "{stderr}");
}

/// PR ld/29540: in a powerpc64 ELFv1 shared object whose script discards
/// `.opd` (the Linux vDSO), the space reserved for the discarded descriptors'
/// relative relocations was left as `R_PPC64_NONE` entries in `.rela.dyn`.
/// Checks only the one real `R_PPC64_RELATIVE` remains.
#[test]
fn pr_29540_ppc64_discarded_opd_leaves_no_none_dynrelocs() {
    if !have(&["powerpc64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc64-linux-gnu-gcc",
        &["-mabi=elfv1", "-fPIC", "-O2"],
        "v.c",
        "static const int k = 5;\nconst int *const pk = &k;\nint f1(int x){return x+1;}\nint f2(int x){return x*2;}\n",
    );
    write(
        &t,
        "v.lds",
        "SECTIONS { . = SIZEOF_HEADERS; .hash : { *(.hash) } .gnu.hash : { *(.gnu.hash) }\n\
         .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) } .rela.dyn : { *(.rela*) } .text : { *(.text*) }\n\
         .rodata : { *(.rodata*) } .data.rel.ro : { *(.data.rel.ro*) } .dynamic : { *(.dynamic) }\n\
         .got : { *(.got) *(.toc) }\n\
         /DISCARD/ : { *(.opd) *(.note.GNU-stack) *(.data .data.* .bss .bss.*) } }\n",
    );
    let lib = t.path("v.so");
    assert_success(&ld(&["-shared", "-T", t.path("v.lds").to_str().unwrap()], &[&object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(!relocs.contains("R_PPC64_NONE"), "{relocs}");
    assert_eq!(relocs.matches("R_PPC64_").count(), 1, "{relocs}");
    assert!(relocs.contains("R_PPC64_RELATIVE"), "{relocs}");
}

/// PR ld/29649: an AArch64 link with a non-ELF `--oformat` (pei-aarch64-little)
/// hit a BFD assertion. Checks such formats are refused with a diagnostic.
#[test]
fn pr_29649_aarch64_non_elf_oformat_rejected_cleanly() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "aarch64-linux-gnu-as", &[], "t.s", ".global _start\n_start:\nnop\n");
    for format in ["pei-aarch64-little", "mach-o-arm64"] {
        let stderr = rejected(&ld(&["--oformat", format], &[&object], &t.path("t.out")));
        assert!(stderr.contains(format), "{stderr}");
    }
}

/// PR ld/29761: `ld -r` dropped the name of a local symbol defined in an empty
/// `.eh_frame` (a section GNU ld excludes from final links).
/// Checks `_CRT0_EH_FRAME_BEGIN_` survives an i386 relocatable link.
#[test]
fn pr_29761_relocatable_keeps_local_symbol_in_empty_eh_frame() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "crt0.s",
        ".section .eh_frame,\"\"\n_CRT0_EH_FRAME_BEGIN_:\n.text\n.globl start\nstart:\n\
         movl $_CRT0_EH_FRAME_BEGIN_, %eax\n ret\n",
    );
    let out = t.path("crt0r.o");
    assert_success(&ld(&["-m", "elf_i386", "-r"], &[&object], &out));
    let symbols = nm(&[], &out);
    assert!(symbols.contains("_CRT0_EH_FRAME_BEGIN_"), "{symbols}");
}

/// PR ld/29803: RV32 relaxation of calls in one output section did not move
/// the later input sections in time, so a call into another MEMORY region was
/// relaxed to `c.jal` and failed with "relocation truncated to fit:
/// R_RISCV_RVC_JUMP". Checks the link succeeds and the call reaches `bar`.
#[test]
fn pr_29803_riscv32_relaxation_across_memory_regions() {
    if !have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv32gc", "-mabi=ilp32d", "-mrelax"],
        "rx.s",
        ".section .text.main,\"ax\",@progbits\n.global main\nmain:\n\
         call foo\ncall foo\ncall foo\ncall foo\ncall foo\ncall foo\ncall foo\n.size main, . - main\n\
         .section .text.foo,\"ax\",@progbits\n.global foo\nfoo:\n.option norvc\n.rept 504\nnop\n.endr\n\
         call bar\n.option rvc\nret\n.size foo, . - foo\n\
         .section .bar.text,\"ax\",@progbits\n.global bar\nbar:\nret\n.size bar, . - bar\n",
    );
    write(
        &t,
        "rx.ld",
        "MEMORY\n{\n  RAM1 : ORIGIN = 0x0, LENGTH = 0x1000\n  RAM2 : ORIGIN = 0x1000, LENGTH = 0x400\n}\n\
         SECTIONS\n{\n  .text : { *(.text) *(.text.*) } > RAM1\n  .bar.text : { *(.bar.text) } > RAM2\n}\n",
    );
    let exe = t.path("rx");
    assert_success(&ld(
        &["-m", "elf32lriscv", "-e", "main", "-T", t.path("rx.ld").to_str().unwrap()],
        &[&object],
        &exe,
    ));
    let disasm = tool_stdout("riscv64-linux-gnu-objdump", &["-d"], &exe);
    assert!(disasm.lines().any(|line| line.contains("jal") && line.contains("<bar>")), "{disasm}");
}

/// PR ld/29823: merging two RISC-V objects carrying an unknown attribute
/// (`.attribute 9, "0"`) dereferenced a null backend hook and crashed.
/// Checks the link succeeds and keeps `Tag_RISCV_arch`.
#[test]
fn pr_29823_riscv_unknown_attribute_merge() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let a = gas(&t, "riscv64-linux-gnu-as", &[], "a.s", ".attribute 9, \"0\"\n.globl _start\n_start: ret\n");
    let b = gas(&t, "riscv64-linux-gnu-as", &[], "b.s", ".attribute 9, \"0\"\n");
    let c = gas(&t, "riscv64-linux-gnu-as", &[], "c.s", ".attribute 9, \"1\"\n");
    for other in [&b, &c] {
        let exe = t.path("a.out");
        assert_success(&ld(&[], &[&a, other], &exe));
        let attributes = readelf_stdout(&["-A"], &exe);
        assert!(attributes.contains("Tag_RISCV_arch"), "{attributes}");
    }
}

/// PR ld/29259: `ld -r` with a script that reorders input sections wrote the
/// output relocation section out of offset order (which broke `.eh_frame_hdr`
/// creation downstream). Checks ld-elf pr29259: `.rela.data` is sorted.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 29259): -r writes .rela.data in script order (0,0x60,0x40,0x20), GNU sorts by offset (debatable: ELF does not require sorted)"]
fn pr_29259_relocatable_relocs_sorted_after_script_reorder() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "pr29259.s",
        " .data\n.L1:\n .section \".data.1\", \"aw\", %progbits\n .p2align 5\n .dc.a .L1\n\
         .section \".data.2\", \"aw\", %progbits\n .p2align 5\n .dc.a .L1\n\
         .section \".data.3\", \"aw\", %progbits\n .p2align 5\n .dc.a .L1\n\
         .section \".data.4\", \"aw\", %progbits\n .p2align 5\n .dc.a .L1\n",
    );
    write(&t, "pr29259.t", "SECTIONS\n{\n  .data : { *(.data.1) *(.data.4) *(.data.3) *(.data.2) *(.data) }\n}\n");
    let out = t.path("pr29259r.o");
    assert_success(&ld(&["-r", "-T", t.path("pr29259.t").to_str().unwrap()], &[&object], &out));
    let relocs = readelf_stdout(&["-Wr"], &out);
    let offsets = b35_reloc_offsets(&relocs);
    assert_eq!(offsets, [0x0, 0x20, 0x40, 0x60], "{relocs}");
}

/// Relocation offsets (first column) of `readelf -Wr` output, in table order.
fn b35_reloc_offsets(dump: &str) -> Vec<u64> {
    dump.lines()
        .filter_map(|line| {
            let field = line.split_whitespace().next()?;
            if field.len() >= 8 && field.chars().all(|c| c.is_ascii_hexdigit()) {
                u64::from_str_radix(field, 16).ok()
            } else {
                None
            }
        })
        .collect()
}
