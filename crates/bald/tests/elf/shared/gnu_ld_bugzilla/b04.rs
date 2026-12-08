//! Batch b04: GNU ld PRs 2218-3103.

use super::*;

/// Link `inputs` with `compiler` (through Bald) and `args`, asserting success.
fn b04_driver_link(t: &TestDir, compiler: &str, args: &[&str], inputs: &[&Path], name: &str) -> PathBuf {
    let out = t.path(name);
    assert_success(&link_with(driver(t, compiler), args, inputs, &out));
    out
}

/// Can `gcc -m32` link a C program through Bald?
fn b04_i386_ok(t: &TestDir) -> bool {
    let probe = t.path("probe32.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    let ok = link_with(driver(t, "gcc"), &["-m32"], &[&probe], &t.path("probe32")).status.success();
    if !ok {
        eprintln!("skipping: no i386 C library");
    }
    ok
}

/// The value of symbol `name` as `nm` prints it.
#[track_caller]
fn b04_sym(file: &Path, name: &str) -> u64 {
    let symbols = nm(&[], file);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(name))
        .unwrap_or_else(|| panic!("no {name} in\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// The `readelf -sW` row of `name` split into fields (Num: Value Size Type
/// Bind Vis Ndx Name).
#[track_caller]
fn b04_symtab_row(file: &Path, name: &str) -> Vec<String> {
    let symbols = readelf_stdout(&["-sW"], file);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(7) == Some(name))
        .unwrap_or_else(|| panic!("no {name} in\n{symbols}"));
    line.split_whitespace().map(str::to_owned).collect()
}

/// PR ld/2262: sparc64 ld failed on a PIC object with initial-exec TLS
/// ("check_relocs: unhandled reloc type 67", `R_SPARC_TLS_IE_HI22`).
/// Checks a shared library mixing IE and GD accesses links and gives the
/// right values to a program run under qemu.
#[test]
fn pr_2262_sparc64_initial_exec_tls_in_shared_library() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let ie = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O1", "-fPIC", "-ftls-model=initial-exec"],
        "ie.c",
        "__thread int var = 42;\nstatic __thread int lvar = 5;\n\
         int get_ie(void) { return var; }\nint get_lvar(void) { return lvar; }\n",
    );
    let gd = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O1", "-fPIC"],
        "gd.c",
        "extern __thread int var;\nint get_gd(void) { return var + 1; }\n",
    );
    let relocs = readelf_stdout(&["-rW"], &ie);
    assert!(relocs.contains("R_SPARC_TLS_IE_HI22"), "{relocs}");
    let lib = b04_driver_link(&t, "sparc64-linux-gnu-gcc", &["-shared"], &[&ie, &gd], "libt.so");
    let main = t.path("m.c");
    std::fs::write(
        &main,
        "#include <stdio.h>\nextern __thread int var;\nextern int get_ie(void), get_lvar(void), get_gd(void);\n\
         int main(void) { var += 100; printf(\"%d %d %d\\n\", get_ie(), get_lvar(), get_gd()); return 0; }\n",
    )
    .unwrap();
    let exe = b04_driver_link(&t, "sparc64-linux-gnu-gcc", &[], &[&main, &lib], "m");
    let out = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "142 5 143\n");
}

/// PR ld/2290 (and PR ld/2589): ld looked for a shared library's DT_NEEDED
/// entries in the default directories before the ones /etc/ld.so.conf
/// lists, the reverse of ld.so, so it could check against a different copy
/// than the one loaded at run time.
/// Checks that, under `--sysroot`, the `libdep.so` in an ld.so.conf
/// directory wins over stale copies in /lib and /usr/lib.
#[test]
fn pr_2290_needed_library_found_via_ld_so_conf_before_default_dirs() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let defaults = ["lib", "usr/lib", "lib64", "usr/lib64", "lib/x86_64-linux-gnu", "usr/lib/x86_64-linux-gnu"];
    for dir in defaults.iter().chain(&["etc", "opt/conf"]) {
        std::fs::create_dir_all(t.path(&format!("sys/{dir}"))).unwrap();
    }
    let new = cc(&t, "gcc", &["-fPIC"], "new.c", "int dep_new(void) { return 2; }\n");
    let old = cc(&t, "gcc", &["-fPIC"], "old.c", "int dep_old(void) { return 1; }\n");
    let shared = |obj: &Path, out: &Path| {
        assert_success(&ld(&["-m", "elf_x86_64", "-shared", "-soname", "libdep.so"], &[obj], out));
    };
    let conf_lib = t.path("sys/opt/conf/libdep.so");
    shared(&new, &conf_lib);
    for dir in defaults {
        shared(&old, &t.path(&format!("sys/{dir}/libdep.so")));
    }
    let user = cc(&t, "gcc", &["-fPIC"], "use.c", "extern int dep_new(void);\nint use(void) { return dep_new(); }\n");
    let libuse = t.path("libuse.so");
    assert_success(&ld(&["-m", "elf_x86_64", "-shared"], &[&user, &conf_lib], &libuse));
    let start = gas(&t, "as", &["--64"], "start.s", ".globl _start\n_start:\n\tcall use\n");
    let sysroot = format!("--sysroot={}", t.path("sys").display());
    let link = || {
        let mut command = gnu();
        command.env_remove("LD_LIBRARY_PATH").env_remove("LD_RUN_PATH");
        link_with(command, &["-m", "elf_x86_64", &sysroot], &[&start, &libuse], &t.path("out"))
    };
    // Without ld.so.conf only the stale copies are found.
    let stderr = rejected(&link());
    assert!(stderr.contains("dep_new"), "{stderr}");
    std::fs::write(t.path("sys/etc/ld.so.conf"), "/opt/conf\n").unwrap();
    assert_success(&link());
}

/// PR ld/2362: on SH, a hidden function named in a version script's
/// `global:` list was exported, though its callers in the library reach it
/// directly, so a program using the library crashed.
/// Checks the hidden function stays local (not in .dynsym) and the program
/// runs under qemu.
#[test]
fn pr_2362_sh4_hidden_symbol_stays_local_despite_version_script() {
    if !have(&["sh4-linux-gnu-gcc", "qemu-sh4-static"]) {
        return;
    }
    let t = TestDir::new();
    let bar = cc(
        &t,
        "sh4-linux-gnu-gcc",
        &["-fPIC"],
        "bar.c",
        "extern int func(void) __attribute((visibility(\"hidden\")));\nint bar(void) { return func() + 1; }\n",
    );
    let bar2 = cc(
        &t,
        "sh4-linux-gnu-gcc",
        &["-fPIC"],
        "bar2.c",
        "int func(void) __attribute((visibility(\"hidden\")));\nint func(void) { return 41; }\n",
    );
    std::fs::write(t.path("bar.ver"), "{global:\nbar;\nfunc;\nlocal:*;};\n").unwrap();
    let args = ["-shared", "-Wl,--version-script,bar.ver"];
    let lib = b04_driver_link(&t, "sh4-linux-gnu-gcc", &args, &[&bar, &bar2], "libbar.so");
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym_defines(&dynsyms, "bar"), "{dynsyms}");
    assert!(!dynsyms.lines().any(|line| line.split_whitespace().nth(7) == Some("func")), "{dynsyms}");
    assert_eq!(b04_symtab_row(&lib, "func")[4], "LOCAL");
    let main = t.path("foo.c");
    std::fs::write(
        &main,
        "#include <stdio.h>\nextern int bar(void);\nint main(void) { printf(\"bar=%d\\n\", bar()); return 0; }\n",
    )
    .unwrap();
    let exe = b04_driver_link(&t, "sh4-linux-gnu-gcc", &[], &[&main, &lib], "foo");
    let out = qemu_run("qemu-sh4-static", "/usr/sh4-linux-gnu", &exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "bar=42\n");
}

/// PR ld/2411: building a shared library with more than 64k sections, so
/// that dynamic symbols live in sections past SHN_LORESERVE, aborted with a
/// BFD internal error (the fix made ld stop with a diagnostic).
/// Checks the link fails with an ordinary diagnostic, not a crash.
#[test]
fn pr_2411_shared_library_with_64k_sections_is_a_clean_error() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = r#" .altmacro
 .macro sec n
  .section .foo.\n,"ax"
  .byte 0
 .endm
 .macro gsec n
  .section .gfoo.\n,"ax"
  .globl gfoo_\n
  .type gfoo_\n,@function
gfoo_\n:
  movl $\n, %eax
  ret
 .endm
 secn = 0
 .rept 65400
  secn = secn + 1
  sec %(secn)
 .endr
 gsec 1
 gsec 2
 gsec 3
"#;
    let object = gas(&t, "as", &["--64"], "sec64k.s", source);
    let stderr = rejected(&ld(&["-m", "elf_x86_64", "-shared"], &[&object], &t.path("libsec64k.so")));
    assert!(stderr.contains("section"), "{stderr}");
}

/// PR ld/2434: `--as-needed` made `g++ -shared` with libsupc++ (also
/// `--whole-archive libsupc++.a`) fail with BFD assertions or a crash.
/// Checks the whole-archive link succeeds, defines `__cxa_throw` itself,
/// does not need libstdc++, and serves a program that throws and catches.
#[test]
fn pr_2434_as_needed_whole_archive_libsupcxx_shared_library() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let mut modes = vec!["-m64"];
    if b04_i386_ok(&t) {
        modes.push("-m32");
    }
    for mode in modes {
        let print = Command::new("g++").args([mode, "-print-file-name=libsupc++.a"]).output().unwrap();
        let supcxx = PathBuf::from(String::from_utf8_lossy(&print.stdout).trim());
        if !supcxx.is_file() {
            eprintln!("skipping {mode}: no libsupc++.a");
            continue;
        }
        let args = [mode, "-shared", "-Wl,--as-needed", "-Wl,--whole-archive"];
        let mut command = driver(&t, "g++");
        command.args(args).arg(&supcxx).arg("-Wl,--no-whole-archive");
        let lib = t.path(&format!("libw{mode}.so"));
        assert_success(&link_with(command, &[], &[], &lib));
        let dynamic = readelf_stdout(&["-dW"], &lib);
        assert!(!dynamic.contains("libstdc++"), "{mode}: {dynamic}");
        assert!(dynsym_defines(&readelf_stdout(&["--dyn-syms", "-W"], &lib), "__cxa_throw"), "{mode}");
        let main = cc(
            &t,
            "g++",
            &[mode],
            &format!("m{mode}.cc"),
            "#include <cstdio>\nint main() { try { throw 7; } catch (int v) { std::printf(\"%d\\n\", v); } }\n",
        );
        let exe = b04_driver_link(&t, "g++", &[mode], &[&main, &lib], &format!("m{mode}"));
        let out = run(&exe);
        assert!(out.status.success(), "{mode}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "7\n", "{mode}");
    }
}

/// PR ld/2443: ld's DWARF reader, used for "undefined reference" locations,
/// treated `DW_AT_call_file 0` (no file) on an inlined subroutine as bad and
/// printed "Dwarf Error: mangled line number section (bad file number)".
/// Checks an undefined reference from such an object is reported plainly,
/// without a DWARF error or a crash.
#[test]
fn pr_2443_dwarf_call_file_zero_in_undefined_reference_diagnostic() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::write(
        t.path("d.c"),
        "extern int missing_fn(int);\nstatic inline int helper(int x) { return missing_fn(x) + 1; }\n\
         int entry(int x) { return helper(x) * 2; }\nint main(void) { return entry(3); }\n",
    )
    .unwrap();
    checked(Command::new("gcc").current_dir(t.dir.path()).args(["-g", "-O2", "-gdwarf-4", "-dA", "-S", "d.c"]));
    let asm = std::fs::read_to_string(t.path("d.s")).unwrap();
    let mut patched = String::new();
    let mut zeroed = 0;
    for line in asm.lines() {
        if line.contains("# DW_AT_call_file") || line.contains("# DW_AT_call_line") {
            let (code, comment) = line.split_once('#').unwrap();
            let directive = code.split_whitespace().next().unwrap();
            patched.push_str(&format!("\t{directive}\t0\t#{comment}\n"));
            zeroed += 1;
        } else {
            patched.push_str(line);
            patched.push('\n');
        }
    }
    assert!(zeroed >= 2, "no DW_AT_call_file in\n{asm}");
    let object = gas(&t, "as", &["--64"], "d0.s", &patched);
    let stderr = rejected(&link_with(driver(&t, "gcc"), &[], &[&object], &t.path("d0")));
    assert!(stderr.contains("undefined reference to `missing_fn'"), "{stderr}");
    assert!(!stderr.to_lowercase().contains("dwarf"), "{stderr}");
    assert!(!stderr.contains("mangled"), "{stderr}");
}

/// PR ld/2513: on i386, a PIC object's general-dynamic access and a non-PIC
/// object's initial-exec access to the same TLS variable were merged into
/// one GOT slot, ignoring their different offset conventions; the program
/// crashed in ld.so.
/// Checks an executable and a shared library mixing GD with IE (`TLS_IE`
/// and `TLS_GOTIE`) access read the right values.
#[test]
fn pr_2513_i386_gd_and_ie_access_to_one_tls_variable() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b04_i386_ok(&t) {
        return;
    }
    let tls = cc(&t, "gcc", &["-m32", "-fPIC"], "tls.c", "__thread int var = 42;\n__thread int var2 = 7;\n");
    let libtls = b04_driver_link(&t, "gcc", &["-m32", "-shared"], &[&tls], "libtls.so");
    let gd = cc(
        &t,
        "gcc",
        &["-m32", "-fPIC"],
        "gd.c",
        "extern __thread int var, var2;\nint get_gd(void) { return var + var2; }\n",
    );
    let exe_main = cc(
        &t,
        "gcc",
        &["-m32", "-fno-pic"],
        "exe.c",
        "#include <stdio.h>\nextern __thread int var, var2;\nextern int get_gd(void);\n\
         int main(void) { var2 = 100; printf(\"%d %d\\n\", get_gd(), var); return 0; }\n",
    );
    for relocs in [readelf_stdout(&["-rW"], &gd), readelf_stdout(&["-rW"], &exe_main)] {
        assert!(relocs.contains("R_386_TLS_GD") || relocs.contains("R_386_TLS_IE"), "{relocs}");
    }
    let exe = b04_driver_link(&t, "gcc", &["-m32", "-no-pie"], &[&gd, &exe_main, &libtls], "exe");
    let out = run(&exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "142 42\n");

    let ie_source = "extern __thread int var;\nint get_ie(void) { return var; }\n";
    let ie_abs = cc(&t, "gcc", &["-m32", "-fno-pic", "-ftls-model=initial-exec"], "ie_abs.c", ie_source);
    let ie_got = cc(&t, "gcc", &["-m32", "-fPIC", "-ftls-model=initial-exec"], "ie_got.c", ie_source);
    let main = t.path("m.c");
    std::fs::write(
        &main,
        "#include <stdio.h>\nextern int get_gd(void), get_ie(void);\n\
         int main(void) { printf(\"%d %d\\n\", get_gd(), get_ie()); return 0; }\n",
    )
    .unwrap();
    for (name, ie, extra) in [("libabs.so", &ie_abs, "-Wl,-z,notext"), ("libgot.so", &ie_got, "-Wl,-z,text")] {
        let lib = b04_driver_link(&t, "gcc", &["-m32", "-shared", extra], &[&gd, ie, &libtls], name);
        let exe = b04_driver_link(&t, "gcc", &["-m32"], &[&main, &lib, &libtls], &format!("m-{name}"));
        let out = run(&exe);
        assert!(out.status.success(), "{name}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "49 42\n", "{name}");
    }
}

/// x86-64 `.eh_frame` input from ld's eh1.s/eh3.s: one CIE whose
/// instructions end in padding, and one FDE for `_start`; `align` is an
/// optional `.align` at the start of the section.
fn b04_eh_source(align: &str) -> String {
    format!(
        "\t.text\n.globl _start\n\t.type _start, %function\n_start:\n.LFB2:\n\t.space 8\n.LCFI0:\n\t.space 8\n\
         .LCFI1:\n\t.space 8\n.LFE2:\n\t.size _start, .-_start\n\t.section .eh_frame,\"a\",%progbits\n{align}\
         .Lframe1:\n\t.long .LECIE1-.LSCIE1\n.LSCIE1:\n\t.long 0x0\n\t.byte 0x1\n\t.string \"\"\n\t.uleb128 0x1\n\
         \t.sleb128 -8\n\t.byte 0x10\n\t.byte 0xc\n\t.uleb128 0x7\n\t.uleb128 0x8\n\t.byte 0x90\n\t.uleb128 0x1\n\
         \t.align 8\n.LECIE1:\n.LSFDE1:\n\t.long .LEFDE1-.LASFDE1\n.LASFDE1:\n\t.long .LASFDE1-.Lframe1\n\
         \t.quad .LFB2\n\t.quad .LFE2-.LFB2\n\t.byte 0x4\n\t.long .LCFI0-.LFB2\n\t.byte 0xe\n\t.uleb128 0x10\n\
         \t.byte 0x86\n\t.uleb128 0x2\n\t.byte 0x4\n\t.long .LCFI1-.LCFI0\n\t.byte 0xd\n\t.uleb128 0x6\n\
         \t.byte 0x0\n\t.byte 0x0\n\t.byte 0x0\n\t.byte 0x0\n.LEFDE1:\n"
    )
}

/// PR ld/2655: ld padded each `.eh_frame` input to its own alignment even
/// when the next input (crtend.o's 4-byte-aligned terminator) had a
/// different one, corrupting the last FDE's length.
/// Checks (with ld's eh1/eh2/eh3 inputs: 8- and 16-aligned FDE sections
/// followed by 8- or 4-aligned zero terminators) that the output parses as
/// one CIE and one FDE covering `_start` with all its CFA rules, and ends
/// in a zero terminator.
#[test]
fn pr_2655_eh_frame_padding_with_mixed_input_alignment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let cases = [
        ("eh1", "", "\t.align 8\n\t.zero 4\n"),
        ("eh2", "", "\t.align 4\n\t.zero 4\n"),
        ("eh3", "\t.align 16\n", "\t.align 8\n\t.zero 8\n"),
    ];
    for (name, align, tail) in cases {
        let main = gas(&t, "as", &["--64"], &format!("{name}.s"), &b04_eh_source(align));
        let tail = format!("\t.section .eh_frame,\"a\",%progbits\n{tail}");
        let end = gas(&t, "as", &["--64"], &format!("{name}a.s"), &tail);
        let exe = t.path(name);
        assert_success(&ld(&["-m", "elf_x86_64", "-Ttext", "0x400078"], &[&main, &end], &exe));
        let out = Command::new("readelf").arg("-wf").arg(&exe).output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success() && stderr.trim().is_empty(), "{name}: {stderr}");
        assert_eq!(stdout.lines().filter(|line| line.ends_with(" CIE")).count(), 1, "{name}: {stdout}");
        let fdes: Vec<_> = stdout.lines().filter(|line| line.contains(" FDE ")).collect();
        assert_eq!(fdes.len(), 1, "{name}: {stdout}");
        assert!(fdes[0].contains("pc=0000000000400078..0000000000400090"), "{name}: {stdout}");
        let rules = ["DW_CFA_def_cfa_offset: 16", "DW_CFA_offset: r6 (rbp) at cfa-16", "DW_CFA_def_cfa_register: r6"];
        for rule in rules {
            assert!(stdout.contains(rule), "{name}: {rule}\n{stdout}");
        }
        assert!(stdout.contains("ZERO terminator"), "{name}: {stdout}");
    }
}

/// PR ld/2657: ld assumed CIEs and FDEs were pointer-aligned when sizing
/// them, so an object whose 0x12-byte CIE put its FDE at offset 0x16
/// (glibc's sysdep.o) got shrunk wrongly.
/// Checks a C++ exception unwinds through a function described by such an
/// unaligned CIE/FDE pair, linked with ordinary g++ objects.
#[test]
fn pr_2657_unaligned_cie_and_fde_still_unwind() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let trampoline = gas(
        &t,
        "as",
        &["--64"],
        "tramp.s",
        "\t.text\n\t.globl trampoline\n\t.type trampoline, @function\ntrampoline:\n\tsubq $8, %rsp\n\
         \tcall *%rdi\n\taddq $8, %rsp\n\tret\n\t.size trampoline, .-trampoline\n\
         \t.section .eh_frame,\"a\",@progbits\n.Lcie:\n\t.long .Lcie_end - .Lcie_start\n.Lcie_start:\n\
         \t.long 0\n\t.byte 1\n\t.string \"zR\"\n\t.uleb128 1\n\t.sleb128 -8\n\t.byte 16\n\t.uleb128 1\n\
         \t.byte 0x1b\n\t.byte 0x0c, 7, 8\n\t.byte 0x90, 1\n.Lcie_end:\n\t.long .Lfde_end - .Lfde_start\n\
         .Lfde_start:\n\t.long .Lfde_start - .Lcie\n\t.long trampoline - .\n\t.long 11\n\t.uleb128 0\n\
         \t.byte 0x44, 0x0e, 16\n\t.byte 0x46, 0x0e, 8\n\t.byte 0, 0, 0\n.Lfde_end:\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let frames = readelf_stdout(&["-wf"], &trampoline);
    assert!(frames.contains("00000016 0000000000000016 0000001a FDE"), "{frames}");
    let main = cc(
        &t,
        "g++",
        &["-O1"],
        "main.cc",
        "#include <cstdio>\nextern \"C\" void trampoline(void (*)());\nstatic void thrower() { throw 42; }\n\
         int main() {\n  try { trampoline(thrower); } catch (int v) { std::printf(\"caught %d\\n\", v); return 0; }\n\
         return 3;\n}\n",
    );
    for (name, first, second) in [("before", &trampoline, &main), ("after", &main, &trampoline)] {
        let exe = b04_driver_link(&t, "g++", &[], &[first, second], name);
        let out = run(&exe);
        assert!(out.status.success(), "{name}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "caught 42\n", "{name}");
    }
}

/// PR ld/2658: powerpc ld crashed linking a shared library with `--relax`
/// from a non-PIC object (one needing text relocations).
/// Checks that link ends in success or a clean diagnostic (Bald refuses
/// narrow absolute relocations in PIC output), and that a PIC build of the
/// same library links with `--relax` and works under qemu.
#[test]
fn pr_2658_ppc32_relax_shared_library() {
    if !have(&["powerpc-linux-gnu-gcc", "qemu-ppc-static"]) {
        return;
    }
    let t = TestDir::new();
    let source = "#include <string.h>\nstatic unsigned char key[8];\nextern int helper(int);\n\
                  int vnc_encrypt(const char *p) { strncpy((char *)key, p, 8); return helper(key[0]) + key[1]; }\n";
    let nopic = cc(&t, "powerpc-linux-gnu-gcc", &["-O1", "-fno-pic"], "vnopic.c", source);
    let pic = cc(&t, "powerpc-linux-gnu-gcc", &["-O1", "-fPIC"], "vpic.c", source);
    let helper = cc(&t, "powerpc-linux-gnu-gcc", &["-O1", "-fPIC"], "h.c", "int helper(int x) { return x * 2; }\n");
    let out = link_with(
        driver(&t, "powerpc-linux-gnu-gcc"),
        &["-shared", "-Wl,--relax"],
        &[&nopic, &helper],
        &t.path("libnopic.so"),
    );
    no_crash(&out);
    let lib = b04_driver_link(&t, "powerpc-linux-gnu-gcc", &["-shared", "-Wl,--relax"], &[&pic, &helper], "libv.so");
    let main = t.path("m.c");
    std::fs::write(
        &main,
        "#include <stdio.h>\nextern int vnc_encrypt(const char *);\n\
         int main(void) { printf(\"%d\\n\", vnc_encrypt(\"AB\")); return 0; }\n",
    )
    .unwrap();
    let exe = b04_driver_link(&t, "powerpc-linux-gnu-gcc", &["-Wl,--relax"], &[&main, &lib], "m");
    let out = qemu_run("qemu-ppc-static", "/usr/powerpc-linux-gnu", &exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "196\n");
}

/// PR ld/2721: an `--as-needed` library given on the command line but not
/// needed by the program did not count when resolving another library's
/// DT_NEEDED entry for it, so ld searched again, found an older copy, and
/// failed with an undefined symbol.
/// Checks the explicit `libfoo.so` satisfies libbar.so's DT_NEEDED even
/// with an older libfoo.so on LD_LIBRARY_PATH or -rpath-link, is dropped
/// from the program's DT_NEEDED, and the program runs.
#[test]
fn pr_2721_as_needed_library_satisfies_another_librarys_dt_needed() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir_all(t.path("old")).unwrap();
    let shared = |args: &[&str], objects: &[&Path], out: &Path| {
        let mut all = vec!["-m", "elf_x86_64", "-shared"];
        all.extend_from_slice(args);
        assert_success(&ld(&all, objects, out));
    };
    let old = cc(&t, "gcc", &["-fPIC"], "f1.c", "int foo1;\n");
    let new = cc(&t, "gcc", &["-fPIC"], "f2.c", "int foo1;\nint foo2 = 5;\n");
    let bar = cc(&t, "gcc", &["-fPIC"], "bar.c", "int foo(void) { extern int foo2; return foo2; }\n");
    shared(&["-soname", "libfoo.so"], &[&old], &t.path("old/libfoo.so"));
    let libfoo = t.path("libfoo.so");
    shared(&["-soname", "libfoo.so"], &[&new], &libfoo);
    let libbar = t.path("libbar.so");
    shared(&["-soname", "libbar.so"], &[&bar, &libfoo], &libbar);
    let main = t.path("m.c");
    std::fs::write(&main, "extern int foo(void);\nint main(void) { return foo() != 5; }\n").unwrap();
    let old_dir = t.path("old").display().to_string();
    let rpath_link = format!("-Wl,-rpath-link,{old_dir}");
    for (name, extra) in [("env", None), ("rpath-link", Some(rpath_link.as_str()))] {
        let mut command = driver(&t, "gcc");
        if extra.is_none() {
            command.env("LD_LIBRARY_PATH", &old_dir);
        }
        command.arg(&main).arg("-Wl,--as-needed").arg(&libfoo).arg(&libbar).arg("-Wl,--no-as-needed");
        command.args(extra);
        let exe = t.path(&format!("m-{name}"));
        assert_success(&link_with(command, &[], &[], &exe));
        let dynamic = readelf_stdout(&["-dW"], &exe);
        assert!(dynamic.contains("[libbar.so]") && !dynamic.contains("[libfoo.so]"), "{name}: {dynamic}");
        let out = run_with_library_path(&exe, t.dir.path());
        assert!(out.status.success(), "{name}: {out:?}");
    }
}

/// PR ld/2754: `ld --warn-unresolved-symbols -b binary /dev/null` crashed
/// writing program headers for an output with nothing to load.
/// Checks the link (reading the /dev/null character device as a binary
/// input) succeeds with a zero-sized `_binary__dev_null_*` symbol set.
#[test]
fn pr_2754_warn_unresolved_with_dev_null_binary_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let out = t.path("devnull");
    let result = ld(&["-m", "elf_x86_64", "--warn-unresolved-symbols", "-b", "binary", "/dev/null"], &[], &out);
    let stderr = no_crash(&result);
    assert!(result.status.success(), "{stderr}");
    assert_eq!(b04_sym(&out, "_binary__dev_null_size"), 0);
    assert_eq!(b04_sym(&out, "_binary__dev_null_start"), b04_sym(&out, "_binary__dev_null_end"));
}

/// PR ld/2864: data placed by a script (`LONG(...)`) into an output section
/// made only of NOBITS input stayed NOBITS, so the data was lost and the
/// section overlapped the next one in the file.
/// Checks the section becomes PROGBITS holding the word, its own input
/// follows the word, and the next NOBITS section starts after it.
#[test]
fn pr_2864_script_data_in_nobits_section_makes_it_progbits() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "nb.s",
        "\t.text\n\t.globl _start\n_start:\n\tret\n\t.section .mybss,\"aw\",@nobits\n\t.p2align 3\n\
         \t.globl buf\nbuf:\n\t.zero 16\n\t.bss\n\t.globl other\nother:\n\t.zero 8\n",
    );
    std::fs::write(
        t.path("nb.t"),
        "SECTIONS {\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n  . = ALIGN(0x1000);\n\
         .data : { *(.data) }\n  .mybss : { LONG(0x12345678) *(.mybss) }\n  __bss_start = .;\n\
         .bss : { *(.bss) }\n  _end = .;\n}\n",
    )
    .unwrap();
    let exe = t.path("nb");
    let script = t.path("nb.t");
    assert_success(&ld(&["-m", "elf_x86_64", "-T", script.to_str().unwrap()], &[&object], &exe));
    let headers = readelf_stdout(&["-SW"], &exe);
    let row = headers.lines().find(|line| line.contains(" .mybss ")).unwrap_or_else(|| panic!("{headers}"));
    assert!(row.contains("PROGBITS"), "{headers}");
    let fields: Vec<_> = row.split_whitespace().collect();
    let at = fields.iter().position(|field| *field == ".mybss").unwrap();
    let address = u64::from_str_radix(fields[at + 2], 16).unwrap();
    let size = u64::from_str_radix(fields[at + 4], 16).unwrap();
    assert_eq!(size, 0x18, "{headers}");
    assert_eq!(b04_sym(&exe, "buf"), address + 8);
    assert_eq!(b04_sym(&exe, "__bss_start"), address + size);
    assert!(b04_sym(&exe, "other") >= address + size);
    let dump = objdump(&["-s", "-j", ".mybss"], &exe);
    assert!(dump.contains("78563412"), "{dump}");
}

/// PR ld/2939: `--cref` kept pointers into the symbol table of an
/// `--as-needed` library that was then dropped, and failed with "symbol
/// `bar' missing from main hash table".
/// Checks `--cref` links with an unneeded and with a needed as-needed
/// library both succeed and print the table, the DT_NEEDED entry following
/// need.
#[test]
fn pr_2939_cref_with_as_needed_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let x = cc(&t, "gcc", &["-fPIC"], "x.c", "int *xp(void) { return 0; }\n");
    let y = cc(&t, "gcc", &["-fPIC"], "y.c", "int bar = 1;\n");
    let z = cc(&t, "gcc", &["-fPIC"], "z.c", "extern int bar;\nint getbar(void) { return bar; }\n");
    assert_success(&ld(&["-m", "elf_x86_64", "-shared"], &[&y], &t.path("liby.so")));
    let dir = t.dir.path().to_str().unwrap();
    let cases = [("libx1.so", vec![x.as_path()], false), ("libz.so", vec![z.as_path(), x.as_path()], true)];
    for (name, inputs, needed) in cases {
        let out = t.path(name);
        // The objects come before the library, so their references decide
        // whether it is needed.
        let mut command = gnu();
        command.args(["-m", "elf_x86_64", "--cref", "-shared"]).args(&inputs);
        command.args(["-L", dir, "--as-needed", "-ly", "--no-as-needed"]);
        let result = link_with(command, &[], &[], &out);
        let stderr = assert_success(&result);
        assert!(!stderr.contains("missing"), "{name}: {stderr}");
        let table = String::from_utf8_lossy(&result.stdout);
        assert!(table.contains("Cross Reference Table") && table.contains("xp"), "{name}: {table}");
        assert!(!needed || table.contains("getbar"), "{name}: {table}");
        let dynamic = readelf_stdout(&["-dW"], &out);
        assert_eq!(dynamic.contains("[liby.so]"), needed, "{name}: {dynamic}");
    }
}

/// PR ld/2984: SH4 local-exec TLS offsets ignored the TLS segment's
/// alignment, so a 4096-aligned `__thread` object came out at TCB + 8 and
/// misaligned.
/// Checks dynamic and static programs see the object 4096-aligned and both
/// TLS variables hold the right values under qemu.
#[test]
fn pr_2984_sh4_local_exec_tls_with_page_alignment() {
    if !have(&["sh4-linux-gnu-gcc", "qemu-sh4-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "sh4-linux-gnu-gcc",
        &["-O0", "-ftls-model=local-exec"],
        "tls.c",
        "#include <stdio.h>\nstruct foo { int i; } __attribute__ ((aligned (4096)));\n__thread struct foo f;\n\
         __thread int g = 7;\nint main (void) {\n  unsigned long a = (unsigned long) &f;\n  f.i = 5;\n\
         printf (\"%s %d %d\\n\", (a & 4095) ? \"FAIL\" : \"OK\", f.i, g);\n  return 0;\n}\n",
    );
    let relocs = readelf_stdout(&["-rW"], &object);
    assert!(relocs.contains("R_SH_TLS_LE_32"), "{relocs}");
    for (name, args) in [("dynamic", &[][..]), ("static", &["-static"][..])] {
        let exe = b04_driver_link(&t, "sh4-linux-gnu-gcc", args, &[&object], name);
        let out = qemu_run("qemu-sh4-static", "/usr/sh4-linux-gnu", &exe);
        assert!(out.status.success(), "{name}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "OK 5 7\n", "{name}");
    }
}

/// `SECTIONS { .text : { *(.text .text.*) } /DISCARD/ : { *(.*) } }`, the
/// script of PRs 3006 and 3009.
const B04_SORT_SCRIPT: &str = "SECTIONS\n{\n  .text : { *(.text .text.*) }\n  /DISCARD/ : { *(.*) }\n}\n";

/// `.text`, `.text.1`, `.text.2`, `.text.3` aligned 16, 32, 8 and 64, each
/// labelled.
const B04_SORT_SOURCE: &str = "\t.section .text.2,\"ax\",@progbits\n\t.p2align 3\ntext2:\n\t.long 0\n\
                               \t.section .text.3,\"ax\",@progbits\n\t.p2align 6\ntext3:\n\t.long 0\n\
                               \t.section .text.1,\"ax\",@progbits\n\t.p2align 5\ntext1:\n\t.long 0\n\
                               \t.text\n\t.p2align 4\ntext:\n\t.long 0\n";

/// PR ld/3006: `--sort-section name` crashed on a script whose `/DISCARD/`
/// statement uses a bare wildcard (`*(.*)`).
/// Checks the link succeeds, keeps `.text`, and orders the input sections
/// by name.
#[test]
fn pr_3006_sort_section_name_with_discard_wildcard() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::write(t.path("sort.t"), B04_SORT_SCRIPT).unwrap();
    let script = t.path("sort.t");
    let foo = cc(&t, "gcc", &[], "x.c", "void foo (void) { }\n");
    let out = t.path("x");
    let args = ["-m", "elf_x86_64", "--sort-section", "name", "-T", script.to_str().unwrap()];
    assert_success(&ld(&args, &[&foo], &out));
    assert!(readelf_stdout(&["-SW"], &out).contains(" .text "));
    b04_sym(&out, "foo");
    let object = gas(&t, "as", &["--64"], "sort.s", B04_SORT_SOURCE);
    let sorted = t.path("sorted");
    assert_success(&ld(&args, &[&object], &sorted));
    let order: Vec<u64> = ["text", "text1", "text2", "text3"].iter().map(|name| b04_sym(&sorted, name)).collect();
    assert!(order.windows(2).all(|pair| pair[0] < pair[1]), "{}", nm(&["-n"], &sorted));
}

/// PR ld/3009: `--sort-section alignment` only sorted the first pattern of
/// a wildcard list like `*(.text .text.*)`.
/// Checks every input section is placed by descending alignment: `.text.3`
/// (64), `.text.1` (32), `.text` (16), `.text.2` (8).
#[test]
fn pr_3009_sort_section_alignment_with_wildcard_list() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::write(t.path("sort.t"), B04_SORT_SCRIPT).unwrap();
    let script = t.path("sort.t");
    let object = gas(&t, "as", &["--64"], "sort.s", B04_SORT_SOURCE);
    let out = t.path("sorted");
    assert_success(&ld(
        &["-m", "elf_x86_64", "--sort-section", "alignment", "-T", script.to_str().unwrap()],
        &[&object],
        &out,
    ));
    let order: Vec<u64> = ["text3", "text1", "text", "text2"].iter().map(|name| b04_sym(&out, name)).collect();
    assert!(order.windows(2).all(|pair| pair[0] < pair[1]), "{}", nm(&["-n"], &out));
}

/// PR ld/3103: after an LMA assignment change, OVERLAY's
/// `__load_start_*`/`__load_stop_*` symbols (load addresses) came out
/// relative to an output section instead of absolute.
/// Checks all four are ABS with the load addresses 0x4000, 0x4010, 0x4010
/// and 0x4030.
#[test]
fn pr_3103_overlay_load_symbols_are_absolute() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "ov.s",
        "\t.section .text1,\"ax\",%progbits\n\t.space 0x10\n\t.section .text2,\"ax\",%progbits\n\t.space 0x20\n\
         \t.text\n\t.space 0x30\n",
    );
    std::fs::write(
        t.path("ov.t"),
        "SECTIONS\n{\n  OVERLAY 0x1000 : AT (0x4000)\n  {\n    .text1 {*(.text1)}\n    .text2 {*(.text2)}\n  }\n\
         /DISCARD/ : { *(.*) }\n}\n",
    )
    .unwrap();
    let script = t.path("ov.t");
    let out = t.path("ov");
    let names = ["__load_start_text1", "__load_stop_text1", "__load_start_text2", "__load_stop_text2"];
    let mut args = vec!["-m", "elf_x86_64", "-T", script.to_str().unwrap()];
    for name in names {
        args.extend(["-u", name]);
    }
    assert_success(&ld(&args, &[&object], &out));
    for (name, value) in names.into_iter().zip([0x4000u64, 0x4010, 0x4010, 0x4030]) {
        let row = b04_symtab_row(&out, name);
        assert_eq!(u64::from_str_radix(&row[1], 16).unwrap(), value, "{name}: {row:?}");
        assert_eq!(row[6], "ABS", "{name}: {row:?}");
    }
}
