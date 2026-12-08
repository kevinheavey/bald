//! Batch b27: GNU ld PRs 23470-24146.

use super::*;

/// Link through `gcc`-style `compiler` with the GNU personality inside the
/// temp dir; the link must succeed. Returns the output path.
fn b27_driver_link(t: &TestDir, compiler: &str, args: &[&str], name: &str) -> PathBuf {
    let out = t.path(name);
    let result = driver(t, compiler).args(args).arg("-o").arg(&out).output().unwrap();
    assert_success(&result);
    out
}

/// The value `nm` gives `symbol` in `image`, if listed.
fn b27_symbol(image: &Path, symbol: &str) -> Option<u64> {
    let symbols = nm(&[], image);
    let line = symbols.lines().find(|line| line.split_whitespace().nth(2) == Some(symbol))?;
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).ok()
}

/// The `readelf -sW` lines whose symbol name (last field) is exactly `name`.
fn b27_symtab_lines(symtab: &str, name: &str) -> Vec<String> {
    symtab
        .lines()
        .filter(|line| line.split_whitespace().count() >= 8 && line.split_whitespace().last() == Some(name))
        .map(str::to_owned)
        .collect()
}

/// PR ld/23499: a symbol the linker script assigns (`_edata`) overrode a
/// definition from a versioned shared library but kept that library's
/// version index, so the new library got a dynamic symbol with an invalid
/// version ("invalid version 21 (max 0)" when linking against it).
/// Checks the overriding `_edata` is exported unversioned (index 1) and the
/// library links cleanly.
#[test]
fn pr_23499_script_assigned_symbol_drops_the_shared_definitions_version() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let v = gas(
        &t,
        "as",
        &[],
        "v.s",
        "\t.data\n\t.globl _edata\n\t.type _edata, @object\n\t.size _edata, 4\n_edata:\t.long 7\n\
         \t.globl v_data\n\t.type v_data, @object\n\t.size v_data, 4\nv_data:\t.long 1\n",
    );
    write(&t, "v.map", "V1 { global: *; };\n");
    let libv = t.path("libv.so");
    assert_success(&ld(&["-shared", "--version-script", t.path("v.map").to_str().unwrap()], &[&v], &libv));
    assert!(readelf_ok(&["--dyn-syms", "-W"], &libv).contains("_edata@@V1"));
    let u = cc(
        &t,
        "gcc",
        &["-fPIC"],
        "u.c",
        "extern char _edata[];\nextern int v_data;\nchar *u_edata(void) { return _edata + v_data; }\n",
    );
    let libu = t.path("libu.so");
    assert_success(&ld(&["-shared"], &[&u, &libv], &libu));
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &libu);
    let edata: Vec<&str> = dynsyms.lines().filter(|line| line.contains(" _edata")).collect();
    assert_eq!(edata.len(), 1, "{dynsyms}");
    assert!(!edata[0].contains('@'), "linker-defined _edata kept libv's version: {dynsyms}");
    assert!(!edata[0].contains(" UND "), "{dynsyms}");
    let versions = readelf_ok(&["-V"], &libu);
    assert!(!versions.contains("Version definition"), "{versions}");
    let w = t.path("libw.so");
    assert_success(&ld(&["-shared"], &[&u, &libu, &libv], &w));
}

/// PR ld/23560: AArch64 long-branch veneers kept the branch target computed
/// before stubs were laid out; when inserting the stubs moved the target
/// section, the veneer jumped to the stale address.
/// Checks a target placed relative to the end of `.text` (so it moves when
/// stubs are added) is reached through the veneers under qemu.
#[test]
fn pr_23560_aarch64_veneer_follows_target_moved_by_stub_layout() {
    if !have(&["aarch64-linux-gnu-as", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "a.s",
        "\t.text\n\t.globl _start\n_start:\n\tbl far1\n\tmov x19, x0\n\tbl far2\n\tadd x0, x0, x19\n\
         \tmov x8, #93\n\tsvc #0\n\
         \t.section .text.far, \"ax\"\n\t.p2align 4\n\tmov w0, #1\n\tret\n\tnop\n\tnop\n\
         far1:\n\tmov w0, #40\n\tret\nfar2:\n\tmov w0, #2\n\tret\n",
    );
    write(
        &t,
        "t.ld",
        "SECTIONS {\n  . = 0x400000;\n  .text : { *(.text) }\n\
         \x20 .far (ADDR(.text) + SIZEOF(.text) + 0x8000000) : { *(.text.far) }\n}\n",
    );
    let exe = t.path("a.out");
    assert_success(&ld(&["-static", "-T", t.path("t.ld").to_str().unwrap()], &[&object], &exe));
    let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(42), "{result:?}");
}

/// PR ld/23591: a hidden reference to `__start___sancov_cntrs` went
/// undefined when the first `__sancov_cntrs` input section was in a
/// discarded COMDAT group, though a kept group still had one.
/// Checks the symbol is defined in the output `__sancov_cntrs`, which holds
/// the kept group's counter.
#[test]
fn pr_23591_start_symbol_survives_discarded_comdat_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "as",
        &[],
        "a.s",
        "\t.hidden __start___sancov_cntrs\n\t.text\n\t.globl _start\n\t.type _start, %function\n\
         _start:\n\t.dc.a __start___sancov_cntrs\n",
    );
    let b = gas(
        &t,
        "as",
        &[],
        "b.s",
        "\t.section .text,\"axG\",%progbits,foo1,comdat\n\t.globl foo1\n\t.type foo1, %function\n\
         foo1:\n\t.byte 0\n",
    );
    let c = gas(
        &t,
        "as",
        &[],
        "c.s",
        "\t.section __sancov_cntrs,\"aG\",%progbits,foo1,comdat\n\t.long 0\n\
         \t.section .text,\"axG\",%progbits,foo1,comdat\n\t.globl foo1\n\t.type foo1, %function\n\
         foo1:\n\t.long 0\n\
         \t.section __sancov_cntrs,\"aG\",%progbits,foo2,comdat\n\t.long 1\n\
         \t.section .text,\"axG\",%progbits,foo2,comdat\n\t.globl foo2\n\t.type foo2, %function\n\
         foo2:\n\t.long 1\n",
    );
    let exe = t.path("a.out");
    assert_success(&ld(&["-e", "_start"], &[&a, &b, &c], &exe));
    let sections = readelf_ok(&["-SW"], &exe);
    let index = sections
        .lines()
        .find(|line| line.contains(" __sancov_cntrs "))
        .and_then(|line| line.split('[').nth(1)?.split(']').next()?.trim().parse::<u32>().ok())
        .unwrap_or_else(|| panic!("no __sancov_cntrs section: {sections}"));
    let symtab = readelf_ok(&["-sW"], &exe);
    let start = b27_symtab_lines(&symtab, "__start___sancov_cntrs");
    assert!(!start.is_empty(), "{symtab}");
    for line in &start {
        assert_eq!(line.split_whitespace().nth(6), Some(index.to_string().as_str()), "{line}");
    }
    let contents = objdump(&["-s", "-j", "__sancov_cntrs"], &exe);
    assert!(contents.contains("01000000"), "{contents}");
}

/// PR ld/23600: with clang/gcc LTO, a linker script `INPUT(main.o)` naming an
/// IR object failed with "skipping incompatible main.o" / "cannot find
/// main.o" because the plugin-claimed file had no architecture.
/// Checks the LTO object is found through `INPUT` and the program runs.
#[test]
fn pr_23600_lto_object_named_by_script_input() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    cc(
        &t,
        "gcc",
        &["-flto", "-O2"],
        "main.c",
        "#include <stdio.h>\nint main(void) { puts(\"lto-input ok\"); return 0; }\n",
    );
    write(&t, "main.ld", "INPUT(main.o)\n");
    let exe = b27_driver_link(&t, "gcc", &["-flto", "-O2", "main.ld"], "main");
    let out = run(&exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "lto-input ok\n");
}

/// PR ld/23653: linking a SPARC object with x86-64 inputs under
/// `-m elf_x86_64 -shared` hit a BFD assertion and segfaulted.
/// Checks a sparc64 object mixed with an x86-64 shared library is refused
/// with an ordinary diagnostic, in either input order.
#[test]
fn pr_23653_sparc_object_in_x86_64_shared_link_is_rejected() {
    if !elf_x86_64_host() || !have(&["sparc64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let sparc =
        cc(&t, "sparc64-linux-gnu-gcc", &["-fPIC"], "bug.c", "extern int b(void);\nint a(void) { return b(); }\n");
    let x86 = cc(&t, "gcc", &["-fPIC"], "b.c", "int b(void) { return 1; }\n");
    let lib = t.path("libb.so");
    assert_success(&ld(&["-shared"], &[&x86], &lib));
    let out = t.path("bug.so");
    rejected(&ld(&["--eh-frame-hdr", "-m", "elf_x86_64", "-shared"], &[&sparc, &lib], &out));
    rejected(&ld(&["--eh-frame-hdr", "-m", "elf_x86_64", "-shared"], &[&lib, &sparc], &out));
}

/// PR ld/23818: with fat LTO objects and a version script making `foo`
/// local, the discarded IR definition of `foo` leaked into the shared
/// library as `GLOBAL DEFAULT ABS foo`.
/// Checks `foo` is not a global symbol of the output while `bar` is exported.
#[test]
fn pr_23818_lto_discarded_ir_symbol_does_not_leak() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-ffat-lto-objects", "-fPIC", "-O2", "-g"];
    cc(&t, "gcc", &flags, "a.c", "void\nfoo ()\n{\n}\n");
    cc(&t, "gcc", &flags, "b.c", "void foo (void);\n\nvoid\nbar (void)\n{\n  foo ();\n}\n");
    write(&t, "v.t", "{\n  global: bar;\n  local: *;\n};\n");
    let lib = b27_driver_link(
        &t,
        "gcc",
        &["-shared", "-flto", "-fPIC", "-O2", "-g", "a.o", "b.o", "-Wl,--version-script,v.t"],
        "x.so",
    );
    let symtab = readelf_ok(&["-sW"], &lib);
    for line in b27_symtab_lines(&symtab, "foo") {
        assert!(!line.contains("GLOBAL") && !line.contains(" ABS "), "{line}\n{symtab}");
    }
    assert!(dynsym_defines(&readelf_ok(&["--dyn-syms", "-W"], &lib), "bar"), "{symtab}");
}

/// PR ld/23825: on RISC-V, a reference from an executable to a TLS variable
/// of a shared library got a COPY reloc into a `.tdata.dyn` that was given
/// no space, so `.preinit_array`/`.init_array` overlapped it and the
/// program crashed.
/// Checks such a program (PIE and non-PIE) has no COPY reloc for the TLS
/// variable and prints its value under qemu.
#[test]
fn pr_23825_riscv_executable_reads_shared_library_tls() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "tmp2.c", "__thread int a = 10;\n");
    write(
        &t,
        "tmp.c",
        "#include <stdio.h>\nextern __thread int a;\nint main (void) { printf (\"a = %d\\n\", a); return 0; }\n",
    );
    b27_driver_link(&t, "riscv64-linux-gnu-gcc", &["-shared", "-fpic", "tmp2.c"], "libtmp.so");
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    for (pie, name) in [("-pie", "pie"), ("-no-pie", "nopie")] {
        let exe = b27_driver_link(&t, "riscv64-linux-gnu-gcc", &[pie, "tmp.c", "libtmp.so", &rpath], name);
        let relocs = readelf_ok(&["-rW"], &exe);
        assert!(!relocs.contains("R_RISCV_COPY"), "{relocs}");
        let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "a = 10\n", "{name}: {result:?}");
    }
}

/// PR ld/23839: in a partial link whose script gives `.ARM.exidx` an
/// address, the exidx relocation offsets were adjusted by the section's VMA
/// and pointed outside the section, corrupting the unwind tables.
/// Checks every `.rel.ARM.exidx` offset lies inside `.ARM.exidx`.
#[test]
fn pr_23839_arm_exidx_relocs_stay_inside_the_section_in_ld_r() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "u.s",
        "\t.syntax unified\n\t.text\n\t.global _start\n\t.type _start, %function\n_start:\n\
         \t.fnstart\n\t.save {r4, lr}\n\t.vsave {d0}\n\t.vsave {d4}\n\tbl _before\n\t.fnend\n\
         \t.fnstart\n\t.save {r4, lr}\n\tbx lr\n\t.fnend\n\
         \t.section .before, \"xa\"\n\t.type _before, %function\n_before:\n\
         \t.fnstart\n\t.save {r4, lr}\n\tbx lr\n\t.fnend\n\
         \t.section .after, \"xa\"\n\t.global __aeabi_unwind_cpp_pr0\n\t.type __aeabi_unwind_cpp_pr0, %function\n\
         __aeabi_unwind_cpp_pr0:\n\t.fnstart\n\t.save {r4, lr}\n\tbx lr\n\t.fnend\n\
         \t.global __aeabi_unwind_cpp_pr1\n\t.type __aeabi_unwind_cpp_pr1, %function\n\
         __aeabi_unwind_cpp_pr1:\n\t.fnstart\n\t.cantunwind\n\tbx lr\n\t.fnend\n",
    );
    write(
        &t,
        "r.ld",
        "SECTIONS\n{\n  .text 0x8000 : { *(.before) *(.text) *(.after) }\n\
         \x20 .ARM.exidx 0x9000 : { *(.ARM.exidx*) }\n}\n",
    );
    let out = t.path("r.o");
    assert_success(&ld(&["-r", "-T", t.path("r.ld").to_str().unwrap()], &[&object], &out));
    let sections = readelf_ok(&["-SW"], &out);
    let exidx: Vec<&str> = sections
        .lines()
        .find(|line| line.contains(" .ARM.exidx "))
        .unwrap_or_else(|| panic!("{sections}"))
        .split(']')
        .nth(1)
        .unwrap()
        .split_whitespace()
        .collect();
    let size = u64::from_str_radix(exidx[4], 16).unwrap();
    assert!(size > 0, "{sections}");
    let relocs = readelf_ok(&["-rW"], &out);
    let table = relocs.split("'.rel.ARM.exidx'").nth(1).unwrap_or_else(|| panic!("{relocs}"));
    let offsets: Vec<u64> = table
        .lines()
        .skip(1)
        .take_while(|line| !line.trim().is_empty())
        .filter_map(|line| u64::from_str_radix(line.split_whitespace().next()?, 16).ok())
        .collect();
    assert!(!offsets.is_empty(), "{relocs}");
    for offset in offsets {
        assert!(offset < size, "exidx reloc at {offset:#x} outside the {size:#x}-byte section:\n{relocs}");
    }
}

/// PR ld/23872: the PE scripts set `__rt_psrelocs_start` before the
/// (4-aligned) runtime pseudo-reloc section was aligned, so after an
/// odd-sized `.rdata$*` input the runtime looked for the relocations at the
/// wrong address.
/// Checks `__rt_psrelocs_start` and `__RUNTIME_PSEUDO_RELOC_LIST__` are
/// 4-aligned and point at the version-2 header (0, 0, 1).
#[test]
fn pr_23872_pe_pseudo_reloc_list_start_is_aligned() {
    if !have(&["x86_64-w64-mingw32-gcc", "clang"]) {
        return;
    }
    let t = TestDir::new();
    let mingw = "x86_64-w64-mingw32-gcc";
    cc(&t, mingw, &[], "d.c", "__declspec(dllexport) int dvar = 5;\n");
    assert_success(&mingw_link(&t, mingw, &["-shared", "d.o"], &t.path("d.dll")));
    cc(&t, mingw, &[], "m.c", "extern int dvar;\nint *p = &dvar;\nint main(void) { return *p; }\n");
    cc(
        &t,
        "clang",
        &["-target", "x86_64-w64-mingw32"],
        "z.s",
        "\t.section .rdata$zzzz,\"dr\"\n\t.p2align 0\n\t.globl oddbyte\noddbyte:\n\t.byte 7\n",
    );
    let exe = t.path("m.exe");
    assert_success(&mingw_link(&t, mingw, &["m.o", "z.o", "d.dll"], &exe));
    let symbols = nm(&[], &exe);
    let start = b27_symbol(&exe, "__rt_psrelocs_start").unwrap_or_else(|| panic!("{symbols}"));
    let odd = b27_symbol(&exe, "oddbyte").unwrap_or_else(|| panic!("{symbols}"));
    assert!(start > odd, "{symbols}");
    assert_eq!(start % 4, 0, "{symbols}");
    assert_eq!(b27_symbol(&exe, "__RUNTIME_PSEUDO_RELOC_LIST__"), Some(start), "{symbols}");
    let range = [format!("--start-address={start:#x}"), format!("--stop-address={:#x}", start + 12)];
    let dump = objdump(&["-s", "-j", ".rdata", &range[0], &range[1]], &exe);
    assert!(dump.contains("00000000 00000000 01000000"), "{dump}");
}

/// PR ld/23904: with `--fix-cortex-a53-843419 -pie`, an erratum-sequence
/// ADRP that TLS relaxation rewrote (to MOVZ) made GNU ld abort ("internal
/// error ... _bfd_aarch64_erratum_843419_branch_to_stub").
/// Checks a TLS initial-exec ADRP at page offset 0xff8 followed by the
/// erratum load pattern links as a PIE and reads the variable under qemu.
#[test]
fn pr_23904_aarch64_erratum_843419_with_tls_adrp_in_pie() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "g.s",
        "\t.text\n\t.p2align 12\npad:\n\t.rept 1022\n\tnop\n\t.endr\n\t.globl get\n\t.type get, %function\n\
         get:\n\tadrp x0, :gottprel:tv\n\tldr x1, [sp]\n\tldr x0, [x0, #:gottprel_lo12:tv]\n\
         \tmrs x2, tpidr_el0\n\tldr w0, [x2, x0]\n\tret\n\t.size get, .-get\n\
         \t.section .tdata,\"awT\",%progbits\n\t.p2align 2\n\t.globl tv\n\t.type tv, %object\n\
         \t.size tv, 4\ntv:\t.long 42\n",
    );
    write(&t, "m.c", "#include <stdio.h>\nint get(void);\nint main(void) { printf(\"tv=%d\\n\", get()); return 0; }\n");
    let exe = b27_driver_link(
        &t,
        "aarch64-linux-gnu-gcc",
        &["-pie", "-fPIE", "-Wl,--fix-cortex-a53-843419", "m.c", "g.s"],
        "p",
    );
    let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "tv=42\n", "{result:?}");
}

/// PR ld/23929: under LTO the IR objects' `.note.gnu.property` was merged
/// into the output, wiping the x86 properties of the real (LTRANS) code.
/// Checks an `-flto -fcf-protection` link keeps the IBT/SHSTK property.
#[test]
fn pr_23929_lto_output_keeps_gnu_property_note() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-flto", "-fcf-protection=full"];
    cc(
        &t,
        "gcc",
        &flags,
        "s.c",
        "void _start(void) { __asm__ volatile(\"mov $60, %%eax; xor %%edi, %%edi; syscall\" ::: \"memory\"); }\n",
    );
    let args = ["-O2", "-flto", "-fcf-protection=full", "-nostdlib", "-static", "s.o"];
    let exe = b27_driver_link(&t, "gcc", &args, "s");
    let notes = readelf_ok(&["-n"], &exe);
    assert!(notes.contains("IBT") && notes.contains("SHSTK"), "{notes}");
    assert!(run(&exe).status.success());
}

/// PR ld/23935: a fat LTO archive member was not used to resolve a
/// reference (`puts`) that only appeared after LTO (from `printf`), giving
/// "undefined reference to `puts'".
/// Checks the static `-nostdlib` link succeeds with `puts` from the archive.
#[test]
fn pr_23935_fat_lto_archive_resolves_reference_added_by_lto() {
    if !elf_x86_64_host() || !have(&["gcc", "gcc-ar"]) {
        return;
    }
    let t = TestDir::new();
    cc(
        &t,
        "gcc",
        &["-flto", "-fno-builtin", "-ffat-lto-objects"],
        "libfoo.c",
        "#include <stdio.h>\nint puts(const char *s) { return 0; }\n",
    );
    checked(Command::new("gcc-ar").current_dir(t.dir.path()).args(["rcs", "libfoo.a", "libfoo.o"]));
    cc(&t, "gcc", &["-flto"], "prog.c", "#include <stdio.h>\nint main() { printf(\"hi\\n\"); return 0; }\n");
    let args = ["-flto", "-Wl,-emain", "-L.", "-static", "-nostdlib", "prog.o", "-lfoo"];
    let exe = b27_driver_link(&t, "gcc", &args, "p");
    let symbols = nm(&[], &exe);
    assert!(symbols.lines().any(|line| line.ends_with(" T puts")), "{symbols}");
}

/// PR ld/23937: on powerpc64le the IRELATIVE reloc for a local ifunc
/// pointed at the resolver's local entry point (resolver+8), so ld.so
/// called it with the wrong TOC.
/// Checks the IRELATIVE addend is the resolver's global entry (`magic`).
#[test]
fn pr_23937_ppc64le_local_ifunc_irelative_uses_global_entry() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &["-a64"],
        "p.s",
        "\t.abiversion 2\n\t.text\n\t.p2align 4,,15\n\t.type implementation, @function\nimplementation:\n\
         .LCF0:\n\taddis 2,12,.TOC.-.LCF0@ha\n\taddi 2,2,.TOC.-.LCF0@l\n\
         \t.localentry implementation,.-implementation\n\tli 3,0\n\tblr\n\
         \t.size implementation,.-implementation\n\
         \t.p2align 4,,15\n\t.type resolver, @function\nresolver:\n\
         .LCF1:\n\taddis 2,12,.TOC.-.LCF1@ha\n\taddi 2,2,.TOC.-.LCF1@l\n\t.localentry resolver,.-resolver\n\
         \taddis 3,2,implementation@toc@ha\n\taddi 3,3,implementation@toc@l\n\tblr\n\
         \t.size resolver,.-resolver\n\t.type magic, @gnu_indirect_function\n\t.set magic,resolver\n\
         \t.section .text.startup,\"ax\",@progbits\n\t.p2align 4,,15\n\t.globl main\n\t.type main, @function\n\
         main:\n.LCF2:\n\taddis 2,12,.TOC.-.LCF2@ha\n\taddi 2,2,.TOC.-.LCF2@l\n\t.localentry main,.-main\n\
         \tmflr 0\n\tstd 0,16(1)\n\tstdu 1,-32(1)\n\tbl magic\n\tnop\n\taddi 1,1,32\n\tld 0,16(1)\n\
         \tmtlr 0\n\tblr\n\t.size main,.-main\n",
    );
    let exe = t.path("a.out");
    assert_success(&ld(&["-melf64lppc", "--defsym", "_start=0"], &[&object], &exe));
    let relocs = readelf_ok(&["-rW"], &exe);
    let irelative =
        relocs.lines().find(|line| line.contains("R_PPC64_IRELATIVE")).unwrap_or_else(|| panic!("{relocs}"));
    let addend = u64::from_str_radix(irelative.split_whitespace().last().unwrap(), 16).unwrap();
    let symtab = readelf_ok(&["-sW"], &exe);
    let magic = b27_symtab_lines(&symtab, "magic");
    assert_eq!(magic.len(), 1, "{symtab}");
    let value = u64::from_str_radix(magic[0].split_whitespace().nth(1).unwrap(), 16).unwrap();
    assert_eq!(addend, value, "IRELATIVE must target the resolver's global entry\n{relocs}\n{symtab}");
}

/// PR ld/23958: an LTO object from a `--whole-archive` archive that defines
/// `dwarf_bytesize@@@ELFUTILS_0.143` gave "multiple definition of
/// `dwarf_bytesize'" between the IR symbol and the LTRANS one.
/// Checks the shared library links and exports `dwarf_bytesize@@ELFUTILS_0.143`.
#[test]
fn pr_23958_lto_whole_archive_symver_default_version() {
    if !elf_x86_64_host() || !have(&["gcc", "gcc-ar"]) {
        return;
    }
    let t = TestDir::new();
    cc(
        &t,
        "gcc",
        &["-flto", "-fPIC"],
        "d.c",
        "void\ndwarf_bytesize (void)\n{\n}\n\n\
         __asm__ (\".symver dwarf_bytesize,dwarf_bytesize@@@ELFUTILS_0.143\");\n",
    );
    checked(Command::new("gcc-ar").current_dir(t.dir.path()).args(["cr", "libdw_pic.a", "d.o"]));
    write(&t, "libdw.map", "ELFUTILS_0.143 {\nglobal:\n  dwarf_bytesize;\n};\n");
    let lib = b27_driver_link(
        &t,
        "gcc",
        &[
            "-flto",
            "-shared",
            "-Wl,--version-script,libdw.map,--no-undefined",
            "-Wl,--whole-archive",
            "libdw_pic.a",
            "-Wl,--no-whole-archive",
        ],
        "libdw.so",
    );
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym_defines(&dynsyms, "dwarf_bytesize@@ELFUTILS_0.143"), "{dynsyms}");
}

/// PR ld/23980: linking powerpc64 objects with a version script under an x86-64
/// emulation segfaulted while hiding symbols (the ppc64 backend used
/// ppc64-only hash-entry fields of the foreign hash table).
/// Checks the mismatched emulation is refused cleanly and the right one
/// links, hiding the `local:` symbol.
#[test]
fn pr_23980_ppc64_objects_with_version_script_under_foreign_emulation() {
    if !have(&["powerpc64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc64-linux-gnu-gcc",
        &["-mabi=elfv2", "-fPIC", "-O2"],
        "w.c",
        "extern int __libc_interposing[];\nint w(void) { return __libc_interposing[0]; }\nint x(void) { return 2; }\n",
    );
    write(&t, "v.map", "FBSD_1.0 { global: w; local: *; };\n");
    let map = t.path("v.map");
    let map = map.to_str().unwrap();
    let out = t.path("t.so");
    rejected(&ld(&["-m", "elf_x86_64", "-shared", "--version-script", map], &[&object], &out));
    assert_success(&ld(&["-shared", "--version-script", map], &[&object], &out));
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &out);
    let w = b27_symtab_lines(&dynsyms, "w@@FBSD_1.0");
    assert!(w.len() == 1 && !w[0].contains(" UND "), "{dynsyms}");
    assert!(b27_symtab_lines(&dynsyms, "x").is_empty(), "{dynsyms}");
}

/// PR ld/24146: an `R_AARCH64_ABS64` against a TLS variable in `.debug_info`
/// (clang `-g` DW_AT_location) was reported as an error ("R_AARCH64_ABS64
/// used with TLS symbol").
/// Checks such a debug reference links without a TLS diagnostic and the
/// program runs.
#[test]
fn pr_24146_aarch64_abs64_to_tls_symbol_in_debug_info() {
    if !have(&["aarch64-linux-gnu-as", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "d.s",
        "\t.text\n\t.globl _start\n_start:\n\tmov x0, #0\n\tmov x8, #93\n\tsvc #0\n\
         \t.section .tbss,\"awT\",%nobits\n\t.p2align 2\n\t.globl a_thread_local\n\
         \t.type a_thread_local, %object\n\t.size a_thread_local, 4\n\t.skip 8\na_thread_local:\n\t.zero 4\n\
         \t.section .debug_info,\"\",%progbits\n\t.xword a_thread_local\n",
    );
    let exe = t.path("d");
    let stderr = assert_success(&ld(&["-static"], &[&object], &exe));
    assert!(!stderr.contains("TLS"), "{stderr}");
    let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(0), "{result:?}");
}

/// PR ld/23648: `--gc-sections` evaluated a script symbol that depends on
/// `MEMORY` (`LENGTH(code)`) as if the region did not exist, so it kept the
/// wrong section, discarded the referenced one and left the symbol at 0.
/// Checks `foo` resolves to `test1`, which is kept, and `test0` is dropped.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 23648): --gc-sections: foo = LENGTH(code) != 8M ? test0 : test1 gives foo=ABS 0 and test1 GC'd"]
fn pr_23648_gc_sections_evaluates_memory_region_lengths() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "t.s",
        " .text\n .global entry\nentry:\n .dc.a foo\n\
         \x20.section .text.test0,\"ax\",%progbits\n .global test0\ntest0:\n .dc.a 0\n\
         \x20.section .text.test1,\"ax\",%progbits\n .global test1\ntest1:\n .dc.a 1\n",
    );
    write(
        &t,
        "t.ld",
        "MEMORY { code : ORIGIN = 0, LENGTH = 8M }\nSECTIONS\n{\n  ENTRY (entry)\n\
         \x20 .text 1M : { *(.text*) } >code\n  /DISCARD/ : { *(*) }\n}\n\
         foo = LENGTH (code) != 8M ? test0 : test1;\n",
    );
    let exe = t.path("a.out");
    assert_success(&ld(&["--gc-sections", "-T", t.path("t.ld").to_str().unwrap()], &[&object], &exe));
    let symbols = nm(&[], &exe);
    let test1 = b27_symbol(&exe, "test1").unwrap_or_else(|| panic!("test1 discarded: {symbols}"));
    assert_eq!(b27_symbol(&exe, "foo"), Some(test1), "{symbols}");
    assert_eq!(b27_symbol(&exe, "test0"), None, "{symbols}");
}
