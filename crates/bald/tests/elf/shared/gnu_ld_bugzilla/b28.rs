//! Batch b28: GNU ld PRs 24156-24685.

use super::*;

/// Link with `compiler <args>` through the GNU personality into `name` in
/// the temp dir; the link must succeed.
fn b28_driver_link(t: &TestDir, compiler: &str, args: &[&str], name: &str) -> PathBuf {
    let exe = t.path(name);
    let out = driver(t, compiler).args(args).arg("-o").arg(&exe).output().unwrap();
    assert_success(&out);
    exe
}

/// Write `bytes` to `name` in the temp dir.
fn b28_file(t: &TestDir, name: &str, bytes: &str) -> PathBuf {
    let path = t.path(name);
    std::fs::write(&path, bytes).unwrap();
    path
}

/// `(vaddr, memsz)` of every program header of `kind` in `readelf -lW`.
fn b28_segments(headers: &str, kind: &str) -> Vec<(u64, u64)> {
    headers
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.first() != Some(&kind) || fields.len() < 6 {
                return None;
            }
            let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).ok();
            Some((hex(fields[2])?, hex(fields[5])?))
        })
        .collect()
}

/// Every PT_PHDR of `exe` lies inside one PT_LOAD.
#[track_caller]
fn b28_assert_phdr_covered(exe: &Path) {
    let headers = readelf_stdout(&["-lW"], exe);
    let loads = b28_segments(&headers, "LOAD");
    for (start, size) in b28_segments(&headers, "PHDR") {
        assert!(
            loads.iter().any(|(at, len)| *at <= start && start + size <= at + len),
            "PT_PHDR at {start:#x} is not covered by a PT_LOAD:\n{headers}"
        );
    }
}

/// The value `nm` gives `symbol` in `image`, if it is listed.
fn b28_symbol(tool: &str, image: &Path, symbol: &str) -> Option<u64> {
    let out = Command::new(tool).arg(image).output().unwrap();
    assert!(out.status.success(), "{tool}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .and_then(|line| u64::from_str_radix(line.split_whitespace().next()?, 16).ok())
}

/// PR ld/24156: `gcc -N -nostdlib` made a PIE whose PT_PHDR lay outside
/// every PT_LOAD, so the dynamic loader (which finds PT_PHDR through
/// AT_PHDR) crashed; fixed ld refuses such a layout ("PHDR segment not
/// covered by LOAD segment").
/// Checks the PIE either fails cleanly or covers PT_PHDR with a PT_LOAD, and
/// that the position-dependent `-N` link has no stray PT_PHDR.
#[test]
fn pr_24156_omagic_program_headers_are_loaded_or_refused() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let source = b28_file(&t, "t.c", "void _start(void) { for (;;) ; }\n");
    let source = source.to_str().unwrap();
    let pie = t.path("t-pie");
    let out = driver(&t, "gcc").args(["-pie", "-fPIE", "-N", "-nostdlib", source, "-o"]).arg(&pie).output().unwrap();
    let stderr = no_crash(&out);
    if out.status.success() {
        b28_assert_phdr_covered(&pie);
    } else {
        assert!(stderr.contains("PHDR"), "{stderr}");
    }
    let exe = b28_driver_link(&t, "gcc", &["-no-pie", "-fno-pie", "-N", "-nostdlib", source], "t-exe");
    b28_assert_phdr_covered(&exe);
}

/// PR ld/24302: with `-z now`, AArch64 ld reserved no lazy TLSDESC GOT slot
/// but still emitted DT_TLSDESC_GOT/DT_TLSDESC_PLT and wrote the PLT entry
/// through the unset (-1) slot offset, corrupting memory.
/// Checks a `-z now` library with a TLSDESC relocation has neither tag.
#[test]
fn pr_24302_aarch64_bind_now_omits_lazy_tlsdesc_tags() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "t.s",
        "\t.section .tdata\nvar:\n\t.word 2\n\t.text\n\
         \tadrp x0, :tlsdesc:var\n\tldr x1, [x0, #:tlsdesc_lo12:var]\n\
         \tadd x0, x0, :tlsdesc_lo12:var\n\t.tlsdesccall var\n\tblr x1\n\
         \tmrs x1, tpidr_el0\n\tadd x0, x1, x0\n\tldr w0, [x0]\n\tret\n",
    );
    let library = t.path("t.so");
    assert_success(&ld(&["-m", "aarch64linux", "-shared", "-z", "now"], &[&object], &library));
    let dynamic = readelf_stdout(&["-dW"], &library);
    assert!(dynamic.contains("BIND_NOW") || dynamic.contains("NOW"), "{dynamic}");
    assert!(!dynamic.contains("TLSDESC_PLT") && !dynamic.contains("TLSDESC_GOT"), "{dynamic}");
    let relocs = readelf_stdout(&["-rW"], &library);
    assert!(relocs.contains("R_AARCH64_TLSDESC"), "{relocs}");
}

/// PR ld/24389: an `ld -r -b binary` object (no float ABI flags) could not be
/// linked into a double-float RISC-V program ("can't link soft-float modules
/// with double-float modules").
/// Checks the link succeeds and the program prints the embedded bytes.
#[test]
fn pr_24389_riscv_binary_blob_links_into_double_float_program() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    b28_file(&t, "data.bin", "hello");
    let blob = t.path("blob.o");
    let mut command = gnu();
    command.current_dir(t.dir.path()).args(["-m", "elf64lriscv", "-r", "-b", "binary", "data.bin", "-o"]).arg(&blob);
    assert_success(&command.output().unwrap());
    let main = b28_file(
        &t,
        "m.c",
        "#include <stdio.h>\nextern const char _binary_data_bin_start[], _binary_data_bin_end[];\n\
         int main(void) {\n  printf(\"%.*s\\n\", (int)(_binary_data_bin_end - _binary_data_bin_start),\n\
         \t _binary_data_bin_start);\n  return 0;\n}\n",
    );
    let inputs = [main.to_str().unwrap(), blob.to_str().unwrap()];
    let exe = b28_driver_link(&t, "riscv64-linux-gnu-gcc", &inputs, "m");
    let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "hello\n", "{result:?}");
}

/// PR ld/24406: `--wrap` was ignored for a call in LTO IR to a function that
/// a regular (non-LTO) object defines, so the real function ran.
/// Checks the IR call to `cook` reaches `__wrap_cook`.
#[test]
fn pr_24406_lto_wrap_redirects_call_to_regular_definition() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let real = cc(&t, "gcc", &["-O2", "-fno-lto"], "b.c", "int cook(void) { return -1; }\n");
    let main = b28_file(
        &t,
        "a.c",
        "#include <stdio.h>\nextern int cook(void);\n\
         int __wrap_cook(void) { puts(\"PASS\"); return 0; }\n\
         int main(void) { if (cook() == -1) __builtin_abort(); return 0; }\n",
    );
    let inputs = ["-O2", "-flto", main.to_str().unwrap(), real.to_str().unwrap(), "-Wl,--wrap=cook"];
    let exe = b28_driver_link(&t, "gcc", &inputs, "a");
    let result = run(&exe);
    assert_eq!(result.status.code(), Some(0), "{result:?}");
    assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n");
}

/// PR ld/24411: division was a syntax error in a MEMORY region's LENGTH
/// (`LENGTH = ((2*1024*1024)/2) + 0x1000`).
/// Checks the script links and LENGTH() evaluates the quotients.
#[test]
fn pr_24411_memory_length_accepts_division() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "t.s", "\t.text\n\t.globl entry\nentry:\n\tret\n");
    let script = b28_file(
        &t,
        "t.ld",
        "MEMORY {\n  ROM (rx) : ORIGIN = 0, LENGTH = ((2*1024*1024)/2) + 0x1000\n\
         RAM (rw) : ORIGIN = 0x20000000, LENGTH = 0x40000 / 4\n}\n\
         SECTIONS { .text : { *(.text*) } > ROM }\n\
         rom_len = LENGTH(ROM);\nram_len = LENGTH(RAM);\n",
    );
    let exe = t.path("t");
    assert_success(&ld(&["-e", "entry", "-T", script.to_str().unwrap()], &[&object], &exe));
    assert_eq!(b28_symbol("nm", &exe, "rom_len"), Some(0x101000));
    assert_eq!(b28_symbol("nm", &exe, "ram_len"), Some(0x10000));
}

/// PR ld/24426: a RISC-V link with a user script that defines no
/// `__global_pointer$` (even an empty script) crashed ld.
/// Checks an empty script links, and a script without `__global_pointer$`
/// gives a program that runs (exit 42).
#[test]
fn pr_24426_riscv_script_without_global_pointer() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-O1", "-fno-pic", "-mcmodel=medlow", "-ffreestanding"],
        "t.c",
        "int counter = 41;\nstatic int one = 1;\nint get(void) { return counter + one; }\n\
         void _start(void) {\n  register long a0 __asm__(\"a0\") = get();\n\
         register long a7 __asm__(\"a7\") = 93;\n\
         __asm__ volatile(\"ecall\" :: \"r\"(a0), \"r\"(a7));\n  for (;;) ;\n}\n",
    );
    let empty = b28_file(&t, "empty.ld", "");
    let out = ld(&["-m", "elf64lriscv", "-static", "-T", empty.to_str().unwrap()], &[&object], &t.path("e"));
    assert_success(&out);
    let script = b28_file(
        &t,
        "s.ld",
        "ENTRY(_start)\nSECTIONS {\n  . = 0x10000;\n  .text : { *(.text*) }\n  . = ALIGN(0x1000);\n\
         .data : { *(.data* .sdata* .sbss* .bss*) }\n}\n",
    );
    let exe = t.path("s");
    assert_success(&ld(&["-m", "elf64lriscv", "-static", "-T", script.to_str().unwrap()], &[&object], &exe));
    let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(42), "{result:?}");
}

/// PR ld/24486: with LTO and `--as-needed`, ld reported "undefined reference
/// to `bar'" for a library's *weak* undefined `bar`, because an IR-only
/// strong reference to `bar` (in a function LTO then dropped) was counted.
/// Checks the link succeeds and the program runs.
#[test]
fn pr_24486_lto_does_not_report_library_weak_undefined() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let weak =
        b28_file(&t, "b.c", "extern void bar(void) __attribute__((weak));\nvoid foo(void) { if (bar) bar(); }\n");
    b28_driver_link(&t, "gcc", &["-shared", "-fpic", "-O2", weak.to_str().unwrap()], "libb.so");
    let flags = b28_file(&t, "c.c", "int FLAGS_verbose;\n");
    let libb = t.path("libb.so");
    let args = ["-shared", "-fpic", "-O2", flags.to_str().unwrap(), "-Wl,--no-as-needed", libb.to_str().unwrap()];
    let libc_ = b28_driver_link(&t, "gcc", &args, "libc_.so");
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "a.c",
        "extern int FLAGS_verbose;\nextern void bar(void);\nint a(void) { return FLAGS_verbose; }\n\
         void unused(void) { bar(); }\nint main(void) { return a(); }\n",
    );
    let (main, libc_, libb) = (main.to_str().unwrap(), libc_.to_str().unwrap(), libb.to_str().unwrap());
    let args = ["-O2", "-flto", main, libc_, "-Wl,--as-needed", libb];
    let exe = b28_driver_link(&t, "gcc", &args, "a");
    let result = run_with_library_path(&exe, t.dir.path());
    assert_eq!(result.status.code(), Some(0), "{result:?}");
}

/// PR ld/24567: a common symbol from a regular archive member overrode the
/// definition in an LTO member of the same archive (inside a group), so the
/// LTO member was loaded twice and ld hit an internal assertion.
/// Checks the links succeed and the IR's initialised definition wins.
#[test]
fn pr_24567_lto_definition_is_not_overridden_by_common() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let cap = cc(&t, "gcc", &["-O2", "-flto"], "cap.c", "int cap_var = 7;\nint get_cap(void) { return cap_var; }\n");
    let sha = cc(&t, "gcc", &["-O2", "-fcommon"], "sha.c", "int cap_var;\nint sha(void) { return cap_var + 1; }\n");
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "main.c",
        "#include <stdio.h>\nint get_cap(void);\nint sha(void);\n\
         int main(void) { printf(\"%d\\n\", get_cap() + sha()); return 0; }\n",
    );
    for (name, members) in [("one.a", [&cap, &sha]), ("two.a", [&sha, &cap])] {
        let archive = t.path(name);
        checked(Command::new("ar").arg("rcs").arg(&archive).args(members));
        let args = ["-O2", "-flto", main.to_str().unwrap(), "-Wl,--start-group", archive.to_str().unwrap()];
        let exe = b28_driver_link(&t, "gcc", &[&args[..], &["-Wl,--end-group"]].concat(), &format!("{name}.exe"));
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "15\n", "{name}: {result:?}");
    }
}

/// PR ld/24574: linking a MinGW DLL directly against another DLL, an
/// auto-imported variable got a plain symbol (`pcode_st`) at its import
/// address table slot, so debuggers showed the IAT slot as the variable.
/// Checks no symbol of that name sits at `__imp_pcode_st`'s address, for a
/// link against the DLL and against its import library.
#[test]
fn pr_24574_pe_auto_import_does_not_name_the_iat_slot() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-nm"]) {
        return;
    }
    let t = TestDir::new();
    let mingw = "x86_64-w64-mingw32-gcc";
    let producer = cc(&t, mingw, &["-O2"], "prod.c", "struct s { int a, b; };\nstruct s pcode_st = { 1, 2 };\n");
    let user = cc(
        &t,
        mingw,
        &["-O2"],
        "test.c",
        "struct s { int a, b; };\nextern struct s pcode_st;\nint get(void) { return pcode_st.b; }\n",
    );
    // The MinGW runtime's relocator, which auto-import requires.
    let runtime = cc(&t, mingw, &["-O2"], "rt.c", "void _pei386_runtime_relocator(void) {}\n");
    let dll = t.path("prod.dll");
    let implib = t.path("libprod.dll.a");
    let implib_arg = format!("--out-implib={}", implib.display());
    let args = ["-m", "i386pep", "--shared", "--export-all-symbols", "-e", "0", &implib_arg];
    assert_success(&ld(&args, &[&producer], &dll));
    for (name, import) in [("direct.dll", &dll), ("implib.dll", &implib)] {
        let out = t.path(name);
        assert_success(&ld(&["-m", "i386pep", "--shared", "-e", "0"], &[&user, &runtime, import], &out));
        let nm = "x86_64-w64-mingw32-nm";
        let iat = b28_symbol(nm, &out, "__imp_pcode_st").expect("__imp_pcode_st");
        assert_ne!(b28_symbol(nm, &out, "pcode_st"), Some(iat), "{name}");
    }
}

/// PR ld/24601: AArch64 local-exec TPREL relocations against a weak
/// undefined thread-local in a link with no TLS segment hit an assertion
/// and crashed ld; an undefined strong one crashed after the error.
/// Checks the weak reference resolves to TP offset 0 and the strong one is a
/// clean "undefined reference" error.
#[test]
fn pr_24601_aarch64_local_exec_against_undefined_thread_local() {
    if !have(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let body = "\t.text\n\t.globl _start\n_start:\n\tmrs x0, tpidr_el0\n\
                \tadd x0, x0, #:tprel_hi12:tls, lsl #12\n\tadd x0, x0, #:tprel_lo12_nc:tls\n\tret\n";
    let weak = gas(&t, "aarch64-linux-gnu-as", &[], "weak.s", &format!("{body}\t.weak tls\n"));
    let exe = t.path("weak");
    assert_success(&ld(&["-m", "aarch64linux"], &[&weak], &exe));
    let out = Command::new("aarch64-linux-gnu-objdump").arg("-d").arg(&exe).output().unwrap();
    let code = String::from_utf8_lossy(&out.stdout).into_owned();
    let adds: Vec<&str> = code.lines().filter(|line| line.contains("\tadd\t")).collect();
    assert_eq!(adds.len(), 2, "{code}");
    // `add x0, x0, #0x0` (with or without `lsl #12`) encodes as 0x91000000
    // or 0x91400000.
    assert!(adds.iter().all(|line| line.contains("91000000") || line.contains("91400000")), "{code}");
    let strong = gas(&t, "aarch64-linux-gnu-as", &[], "strong.s", body);
    let stderr = rejected(&ld(&["-m", "aarch64linux"], &[&strong], &t.path("strong")));
    assert!(stderr.contains("undefined reference to `tls'"), "{stderr}");
}

/// PR ld/24355: ppc32 ld segfaulted in ppc_finish_symbols writing a glink
/// stub for a local symbol whose PLT entry had been dropped (refcount zero),
/// as with `longcall` inline PLT sequences to local functions.
/// Checks a `--gc-sections` link where one local longcall target loses its
/// only caller works, static and dynamic.
#[test]
fn pr_24355_ppc32_local_longcall_with_dropped_plt_reference() {
    if !have(&["powerpc-linux-gnu-gcc", "qemu-ppc-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc-linux-gnu-gcc",
        &["-O2", "-ffunction-sections"],
        "l.c",
        "#include <stdio.h>\n\
         static __attribute__((longcall, noinline)) int callee(void) { return 40; }\n\
         static __attribute__((longcall, noinline)) int other(void) { return 2; }\n\
         int unused_fn(void) { return other(); }\n\
         int main(void) { printf(\"%d\\n\", callee() + 2); return 0; }\n",
    );
    for mode in ["-static", "-no-pie"] {
        let name = format!("l{mode}");
        let args = [mode, "-Wl,--gc-sections", object.to_str().unwrap()];
        let exe = b28_driver_link(&t, "powerpc-linux-gnu-gcc", &args, &name);
        let result = qemu_run("qemu-ppc-static", "/usr/powerpc-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "42\n", "{mode}: {result:?}");
    }
}

/// PR ld/24673: RISC-V executables with `-fPIC` general-dynamic access to a
/// local thread-local got a spurious R_RISCV_NONE (no-pie) or needless
/// DTPMOD dynamic relocations, from over-reserved `.rela.dyn` space.
/// Checks no R_RISCV_NONE in either, no TLS dynamic relocation in the
/// position-dependent one, and both run.
#[test]
fn pr_24673_riscv_local_tls_gd_has_no_spurious_dynamic_relocs() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fPIC"],
        "d.c",
        "#include <stdio.h>\nstatic __thread int a = 5;\nint foo(void) { return a; }\n\
         int main(void) { printf(\"%d\\n\", foo()); return 0; }\n",
    );
    for mode in ["-no-pie", "-pie"] {
        let exe = b28_driver_link(&t, "riscv64-linux-gnu-gcc", &[mode, object.to_str().unwrap()], &format!("d{mode}"));
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(!relocs.contains("R_RISCV_NONE"), "{mode}: {relocs}");
        if mode == "-no-pie" {
            assert!(!relocs.contains("R_RISCV_TLS_"), "{mode}: {relocs}");
        }
        let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "5\n", "{mode}: {result:?}");
    }
}

/// PR ld/24676: RISC-V general-dynamic access to a thread-local the
/// executable itself defines kept DTPMOD/DTPREL dynamic relocations for it
/// (later R_RISCV_NONE padding), though it cannot be preempted.
/// Checks only the library's variable gets TLS dynamic relocations, with no
/// R_RISCV_NONE, and the program reads both variables.
#[test]
fn pr_24676_riscv_gd_to_executable_thread_local_needs_no_dynamic_reloc() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let lib_src = b28_file(&t, "lib.c", "__thread int b = 7;\n");
    let lib_args = ["-fPIC", "-shared", "-Wl,-soname,libb.so", lib_src.to_str().unwrap()];
    let library = b28_driver_link(&t, "riscv64-linux-gnu-gcc", &lib_args, "libb.so");
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fPIC", "-ftls-model=global-dynamic"],
        "m.c",
        "#include <stdio.h>\n__thread int a = 35;\nextern __thread int b;\n\
         int main(void) { printf(\"%d\\n\", a + b); return 0; }\n",
    );
    let args = ["-no-pie", object.to_str().unwrap(), library.to_str().unwrap()];
    let exe = b28_driver_link(&t, "riscv64-linux-gnu-gcc", &args, "m");
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(!relocs.contains("R_RISCV_NONE"), "{relocs}");
    let tls: Vec<&str> = relocs.lines().filter(|line| line.contains("R_RISCV_TLS_")).collect();
    assert!(!tls.is_empty() && tls.iter().all(|line| line.ends_with(" b + 0")), "{relocs}");
    let result = Command::new("qemu-riscv64-static")
        .args(["-L", "/usr/riscv64-linux-gnu"])
        .arg(&exe)
        .env("LD_LIBRARY_PATH", t.dir.path())
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&result.stdout), "42\n", "{result:?}");
}

/// PR ld/24683: in a RISC-V shared library, an R_RISCV_CALL (as opposed to
/// R_RISCV_CALL_PLT) to an undefined function branched to address 0 instead
/// of its PLT entry.
/// Checks `R_RISCV_CALL` to undefined `foo` and to preemptible `bar` both
/// reach their PLT entries, like `call bar@plt`.
#[test]
fn pr_24683_riscv_call_reloc_goes_through_plt_in_shared_library() {
    if !have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let caller = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "c.s",
        "\t.globl test, foo, bar\n\t.text\ntest:\n\
         \t.reloc ., R_RISCV_CALL, foo\n\tauipc ra, 0\n\tjalr ra, 0(ra)\n\
         \t.reloc ., R_RISCV_CALL, bar\n\tauipc ra, 0\n\tjalr ra, 0(ra)\n\
         \tcall bar@plt\n\tret\n",
    );
    let callee = gas(&t, "riscv64-linux-gnu-as", &[], "b.s", "\t.globl bar\n\t.text\nbar:\n\tret\n");
    let library = t.path("c.so");
    assert_success(&ld(&["-m", "elf64lriscv", "-shared"], &[&caller, &callee], &library));
    let out = Command::new("riscv64-linux-gnu-objdump").arg("-d").arg(&library).output().unwrap();
    let code = String::from_utf8_lossy(&out.stdout).into_owned();
    let test: Vec<&str> =
        code.lines().skip_while(|line| !line.ends_with("<test>:")).take_while(|line| !line.is_empty()).collect();
    let targets: Vec<&str> = test.iter().filter(|line| line.contains("jal")).copied().collect();
    assert_eq!(targets.len(), 3, "{code}");
    assert!(targets[0].contains("<foo@plt>"), "{code}");
    assert!(targets[1].contains("<bar@plt>") && targets[2].contains("<bar@plt>"), "{code}");
    let relocs = readelf_stdout(&["-rW"], &library);
    assert!(relocs.lines().any(|line| line.contains("R_RISCV_JUMP_SLOT") && line.ends_with(" foo + 0")), "{relocs}");
}

/// PR ld/24523: `ld -m m68kelf -r -b binary` failed ("failed to merge target
/// specific data") because m68k refused to merge flags from a non-ELF input.
/// Checks an empty and a non-empty binary blob link `-r`, and the blob links
/// into a program that prints it.
#[test]
fn pr_24523_m68k_binary_input_relocatable_link() {
    if !have(&["m68k-linux-gnu-gcc", "qemu-m68k-static"]) {
        return;
    }
    let t = TestDir::new();
    b28_file(&t, "empty.bin", "");
    b28_file(&t, "data.bin", "hello");
    for name in ["empty", "data"] {
        let blob = t.path(&format!("{name}.o"));
        let input = format!("{name}.bin");
        let mut command = gnu();
        command.current_dir(t.dir.path()).args(["-m", "m68kelf", "-r", "-b", "binary", &input, "-o"]).arg(&blob);
        assert_success(&command.output().unwrap());
    }
    let main = b28_file(
        &t,
        "m.c",
        "#include <stdio.h>\nextern const char _binary_data_bin_start[], _binary_data_bin_end[];\n\
         int main(void) {\n  printf(\"%.*s\\n\", (int)(_binary_data_bin_end - _binary_data_bin_start),\n\
         \t _binary_data_bin_start);\n  return 0;\n}\n",
    );
    let blob = t.path("data.o");
    let exe = b28_driver_link(&t, "m68k-linux-gnu-gcc", &[main.to_str().unwrap(), blob.to_str().unwrap()], "m");
    let result = qemu_run("qemu-m68k-static", "/usr/m68k-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "hello\n", "{result:?}");
}
