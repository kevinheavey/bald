//! Batch b17: GNU ld PRs 15780-16803.

use super::*;

/// The value of symbol `name` in `nm` output.
fn b17_nm_value(listing: &str, name: &str) -> u64 {
    let line = listing.lines().find(|l| l.split_whitespace().nth(2) == Some(name)).unwrap_or_else(|| {
        panic!("no {name} in:\n{listing}");
    });
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// Run `exe` under `qemu` with `-L sysroot`, asserting it exits 0 and
/// returning its standard output.
#[track_caller]
fn b17_qemu_stdout(qemu: &str, sysroot: &str, exe: &Path) -> String {
    let ran = qemu_run(qemu, sysroot, exe);
    assert!(ran.status.success(), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

/// PR ld/15877: with `-fPIC` objects (ARM's Android default), the
/// `--gc-sections` + `KEEP` test (pr14265) lost the kept `.foo1.*` and
/// `.foo2.*` input sections, so the script's ASSERTs failed.
/// Checks an ARM `-fPIC` object links and the KEEP'd sections stay 4 bytes each.
#[test]
fn pr_15877_arm_pic_gc_sections_keeps_kept_sections() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-fPIC"],
        "pr14265.c",
        "int foo0 __attribute__((used,section(\".foo0.0\")));\n\
         int foo1 __attribute__((used,section(\".foo1.0\")));\n\
         int foo2 __attribute__((used,section(\".foo2.0\")));\n\
         extern unsigned long __foo0_start, __foo0_end, __foo1_start, __foo1_end, __foo2_start, __foo2_end;\n\
         int main (void) { return ((__foo0_end - __foo0_start) - (__foo1_end - __foo1_start)\n\
         - (__foo2_end - __foo2_start)); }\n",
    );
    write(
        &t,
        "pr14265.t",
        "SECTIONS\n{\n  .text : { *(.text) }\n  __foo0_start = .;\n  .foo0 : { *(.foo0.*) }\n  __foo0_end = .;\n\
         __foo1_start = .;\n  .foo1 : { KEEP(*(.foo1.*)) }\n  __foo1_end = .;\n\
         .foo2 : {\n    __foo2_start = .;\n    KEEP(*(.foo2.*))\n    __foo2_end = .;\n  }\n\
         /DISCARD/ : { *(*) }\n}\n\
         ASSERT (__foo1_start < __foo1_end, \"foo1 not KEPT\");\n\
         ASSERT ((__foo1_end - __foo1_start) == (__foo2_end - __foo2_start),\"foo2 not KEPT\");\n",
    );
    let script = t.path("pr14265.t");
    let out = t.path("pr14265");
    let args = ["-m", "armelf_linux_eabi", "--gc-sections", "-T", script.to_str().unwrap(), "-e", "0"];
    assert_success(&ld(&args, &[&object], &out));
    let symbols = nm(&["-n"], &out);
    assert!(symbols.contains(" D foo1") && symbols.contains(" D foo2"), "{symbols}");
    let size =
        |sym: &str| b17_nm_value(&symbols, &format!("__{sym}_end")) - b17_nm_value(&symbols, &format!("__{sym}_start"));
    assert_eq!(size("foo1"), 4, "{symbols}");
    assert_eq!(size("foo2"), 4, "{symbols}");
}

/// PR ld/16017: a shared library for a Thumb-only core (Cortex-M3) got ARM
/// PLT entries and a `blx` into them, which such a core cannot execute
/// (GNU ld now refuses or emits Thumb-2 PLT code).
/// Checks the PLT holds no ARM-state entries and the call reaches it with `bl`.
#[test]
fn pr_16017_thumb_only_shared_library_gets_thumb_plt() {
    if !have(&["arm-linux-gnueabihf-gcc", "arm-linux-gnueabihf-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-fPIC", "-mcpu=cortex-m3", "-mthumb", "-mfloat-abi=soft", "-O0"];
    let object = cc(&t, "arm-linux-gnueabihf-gcc", &flags, "test.c", "int foo();\nint bar() { return foo(); }\n");
    let attrs = readelf_stdout(&["-A"], &object);
    assert!(attrs.contains("Microcontroller"), "{attrs}");
    let lib = t.path("libtest.so");
    let out = ld(&["-m", "armelf_linux_eabi", "-shared"], &[&object], &lib);
    let stderr = no_crash(&out);
    if !out.status.success() {
        // A clean refusal is what GNU ld's fix does.
        assert!(!stderr.is_empty());
        return;
    }
    let plt = tool_stdout("arm-linux-gnueabihf-objdump", &["-d", "-j", ".plt"], &lib);
    // ARM-state PLT words: `push {lr}`, `add ip, pc, #..`, `ldr pc, [ip, #..]!`.
    for arm in ["e52de004", "e28fc6", "e5bcf"] {
        assert!(!plt.contains(arm), "ARM instruction {arm} in a Thumb-only PLT:\n{plt}");
    }
    assert!(plt.contains("ldr.w\tpc, [ip]"), "{plt}");
    let text = tool_stdout("arm-linux-gnueabihf-objdump", &["-d", "-j", ".text"], &lib);
    let call = text.lines().find(|l| l.contains("@plt")).unwrap_or_else(|| panic!("no PLT call:\n{text}"));
    assert!(call.contains("\tbl\t"), "the call must stay in Thumb state: {call}");
}

/// PR ld/16127: the contents of an initialised input section placed in a
/// `(NOLOAD)` output section were still written into the file.
/// Checks the NOLOAD section is NOBITS, its bytes are absent, and the
/// following code section is intact.
#[test]
fn pr_16127_noload_output_section_contents_not_written() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".text\n.globl _start\n_start: ret\n.section .ub,\"aw\",@nobits\n.space 0x100\n\
         .section .idata0,\"aw\",@progbits\n.fill 0x720,1,0x5a\n\
         .section .text2,\"ax\",@progbits\n.fill 0x40,1,0x90\n",
    );
    write(
        &t,
        "s.ld",
        "SECTIONS {\n  .text 0x10000 : { *(.text) }\n  .nl 0x20000 (NOLOAD) : { *(.ub) *(.idata0) }\n\
         .code 0x30000 : { *(.text2) }\n}\n",
    );
    let script = t.path("s.ld");
    let exe = t.path("a");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &exe));
    let sections = readelf_stdout(&["-SW"], &exe);
    let nl = sections.lines().find(|l| l.contains(" .nl ")).unwrap_or_else(|| panic!("{sections}"));
    assert!(nl.contains("NOBITS") && nl.contains(" 000820 "), "{nl}");
    let bytes = std::fs::read(&exe).unwrap();
    assert!(!bytes.windows(16).any(|w| w.iter().all(|&b| b == 0x5a)), "NOLOAD contents were written to the file");
    let code = objdump(&["-s", "-j", ".code"], &exe);
    assert_eq!(code.matches("90909090").count(), 16, "{code}");
}

/// PR ld/16340: AArch64 computed the GOT slot of an initial-exec TLS access
/// and the slot its `R_AARCH64_TLS_TPREL64` relocated from different
/// offsets when `.got` was not at the start of its output section.
/// Checks a PIE with `.got` placed after other data in one output section
/// reads both thread-locals of a shared library correctly.
#[test]
fn pr_16340_aarch64_initial_exec_tls_with_got_inside_output_section() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "lib.c", "__thread int tv = 42;\n__thread int tw = 7;\n");
    write(
        &t,
        "m.c",
        "#include <stdio.h>\nextern __thread int tv, tw;\n\
         long pad[8] __attribute__((section(\".mydata\"))) = {1};\n\
         int main(void) { printf(\"%d %d\\n\", tv, tw); return 0; }\n",
    );
    write(&t, "ins.ld", "SECTIONS { .mydata : { *(.mydata) *(.got) } } INSERT BEFORE .data;\n");
    let lib = t.path("libt.so");
    let out = driver(&t, "aarch64-linux-gnu-gcc").args(["-fPIC", "-shared", "lib.c", "-o"]).arg(&lib).output();
    assert_success(&out.unwrap());
    let exe = t.path("m");
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let out = driver(&t, "aarch64-linux-gnu-gcc")
        .args(["-fPIE", "-pie", "-ftls-model=initial-exec", "m.c", "-L.", "-lt", "-Wl,-T,ins.ld", rpath.as_str(), "-o"])
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert_eq!(relocs.matches("R_AARCH64_TLS_TPREL64").count(), 2, "{relocs}");
    let sections = readelf_stdout(&["-SW"], &exe);
    assert!(sections.contains(" .mydata ") && !sections.contains(" .got "), "{sections}");
    assert_eq!(b17_qemu_stdout("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe), "42 7\n");
}

/// PR ld/16345: `.eh_frame` whose relocations are not sorted by offset (as
/// `ld -r` of objects with different text sections could produce) made GNU
/// ld report "error in .eh_frame; no .eh_frame_hdr table will be created".
/// Checks both FDEs are kept, correct, and indexed by `.eh_frame_hdr`.
#[test]
fn pr_16345_eh_frame_with_unsorted_relocations() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "h.s",
        "\t.text\n\t.globl _start\n_start:\tcall bar\n\tret\nbar:\tret\n\
         \t.section .init,\"ax\",@progbits\n\t.globl baz\nbaz:\tret\n\
         \t.section .eh_frame,\"a\",@progbits\n\
         \t.reloc .Lpc2, R_X86_64_PC32, baz\n\t.reloc .Lpc1, R_X86_64_PC32, _start\n\
         .Lcie:\t.long .Lcie_end - .Lcie_start\n.Lcie_start:\n\t.long 0\n\t.byte 1\n\t.string \"zR\"\n\
         \t.uleb128 1\n\t.sleb128 -8\n\t.uleb128 16\n\t.uleb128 1\n\t.byte 0x1b\n\
         \t.byte 0x0c, 7, 8\n\t.byte 0x90, 1\n\t.balign 8\n.Lcie_end:\n\
         .Lf1:\t.long .Lf1_end - .Lf1_start\n.Lf1_start:\n\t.long .Lf1_start - .Lcie\n\
         .Lpc1:\t.long 0\n\t.long 6\n\t.uleb128 0\n\t.balign 8\n.Lf1_end:\n\
         .Lf2:\t.long .Lf2_end - .Lf2_start\n.Lf2_start:\n\t.long .Lf2_start - .Lcie\n\
         .Lpc2:\t.long 0\n\t.long 1\n\t.uleb128 0\n\t.balign 8\n.Lf2_end:\n",
    );
    let relocs = readelf_stdout(&["-rW"], &object);
    let baz_at = relocs.find("baz + 0").unwrap();
    assert!(baz_at < relocs.find("_start + 0").unwrap(), "the relocations must be out of order:\n{relocs}");
    let exe = t.path("h");
    let stderr = assert_success(&ld(&["--eh-frame-hdr"], &[&object], &exe));
    assert!(!stderr.contains("error in"), "{stderr}");
    let symbols = nm(&[], &exe);
    let start = b17_nm_value(&symbols, "_start");
    let baz = b17_nm_value(&symbols, "baz");
    let frames = readelf_stdout(&["--debug-dump=frames"], &exe);
    assert!(frames.contains(&format!("pc={start:016x}..{:016x}", start + 6)), "{frames}");
    assert!(frames.contains(&format!("pc={baz:016x}..{:016x}", baz + 1)), "{frames}");
    let hdr = readelf_stdout(&["-x", ".eh_frame_hdr"], &exe);
    let first = hdr.lines().find(|l| l.trim_start().starts_with("0x")).unwrap_or_else(|| panic!("{hdr}"));
    assert_eq!(first.split_whitespace().nth(3), Some("02000000"), "fde_count:\n{hdr}");
}

/// PR ld/16403: with `--as-needed`, a shared library in a GROUP (like
/// glibc's `libc.so` script) that was needed only by a later archive member
/// of the same group was dropped, giving a spurious undefined reference.
/// Checks the link succeeds under `--no-undefined` and records the library.
#[test]
fn pr_16403_as_needed_group_library_needed_by_archive_member() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let real = cc(&t, "gcc", &["-fPIC"], "real.c", "void need_me(void) {}\n");
    let lib = t.path("libreal.so");
    assert_success(&ld(&["-shared", "-soname", "libreal.so"], &[&real], &lib));
    let member = cc(&t, "gcc", &["-fPIC"], "n.c", "void need_me(void);\nvoid helper(void) { need_me(); }\n");
    checked(Command::new("ar").arg("rcs").arg(t.path("libnon.a")).arg(&member));
    write(&t, "libmy.so", "GROUP ( libreal.so libnon.a )\n");
    let object = cc(&t, "gcc", &["-fPIC"], "f.c", "void helper(void);\nvoid fun(void) { helper(); }\n");
    let dir = format!("-L{}", t.dir.path().display());
    let out = t.path("f.so");
    let args = ["-shared", "--as-needed", "--no-undefined", dir.as_str(), "-lmy"];
    let stderr = assert_success(&ld(&args, &[&object], &out));
    assert!(!stderr.contains("undefined"), "{stderr}");
    let dynamic = readelf_stdout(&["-dW"], &out);
    assert!(dynamic.contains("Shared library: [libreal.so]"), "{dynamic}");
}

/// PR ld/16546: on ppc32, `--relax` rewrote the `__tls_get_addr` call
/// relocation of a GD/LD TLS sequence, so the later TLS optimisation of a
/// static link hit an assertion.
/// Checks a static `--relax` link of GD and LD accesses runs correctly.
#[test]
fn pr_16546_ppc32_relax_with_tls_get_addr_calls() {
    if !have(&["powerpc-linux-gnu-gcc", "qemu-ppc-static"]) {
        return;
    }
    let t = TestDir::new();
    let gd = cc(
        &t,
        "powerpc-linux-gnu-gcc",
        &["-fPIC", "-O2", "-ftls-model=global-dynamic"],
        "g.c",
        "extern __thread int tv;\nint get_tv(void) { return tv + 1; }\n",
    );
    assert!(readelf_stdout(&["-rW"], &gd).contains("R_PPC_TLSGD"));
    let ldm = cc(
        &t,
        "powerpc-linux-gnu-gcc",
        &["-fPIC", "-O2", "-ftls-model=local-dynamic"],
        "t.c",
        "#include <stdio.h>\n__thread int tv = 5;\nstatic __thread int ts = 9;\nint get_tv(void);\n\
         int get_ts(void);\nint main(void) { printf(\"%d %d\\n\", get_tv(), get_ts()); return 0; }\n\
         int get_ts(void) { return ts; }\n",
    );
    let exe = t.path("x");
    let out = link_with(driver(&t, "powerpc-linux-gnu-gcc"), &["-static", "-Wl,--relax"], &[&ldm, &gd], &exe);
    assert_success(&out);
    assert_eq!(b17_qemu_stdout("qemu-ppc-static", "/usr/powerpc-linux-gnu", &exe), "6 9\n");
}

/// PR ld/16548: ARM PLT entries encode only 28 bits of the PLT-to-GOT
/// displacement, so a GOT more than 256 MiB away hit an assertion; GNU ld
/// added `--long-plt`.
/// Checks a library whose `.got` is 768 MiB past its PLT calls through the
/// PLT correctly with `--long-plt` (and that a plain link does not crash).
#[test]
fn pr_16548_arm_plt_reaches_distant_got() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "lib.c", "int foo(void);\nint bar(void) { return foo() + 1; }\n");
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nint bar(void);\nint foo(void) { return 41; }\n\
         int main(void) { printf(\"%d\\n\", bar()); return 0; }\n",
    );
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    for (name, long) in [("plain", None), ("long", Some("-Wl,--long-plt"))] {
        let lib = t.path(&format!("lib{name}.so"));
        let mut command = driver(&t, "arm-linux-gnueabihf-gcc");
        command.args(["-marm", "-fPIC", "-shared", "lib.c", "-Wl,--section-start=.got=0x30000000"]).args(long);
        let out = command.arg("-o").arg(&lib).output().unwrap();
        no_crash(&out);
        if !out.status.success() {
            assert!(long.is_none(), "--long-plt must handle the distance: {}", String::from_utf8_lossy(&out.stderr));
            continue;
        }
        let exe = t.path(&format!("m{name}"));
        let lib_flag = format!("-l{name}");
        let mut command = driver(&t, "arm-linux-gnueabihf-gcc");
        command.args(["main.c", "-L.", lib_flag.as_str(), rpath.as_str(), "-o"]).arg(&exe);
        assert_success(&command.output().unwrap());
        assert_eq!(b17_qemu_stdout("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe), "42\n", "{name}");
    }
}

/// PR ld/16563: linking LTO and non-LTO C++ objects together produced a
/// corrupt `.eh_frame` (an FDE with an invalid CIE pointer).
/// Checks `readelf` finds no problem in the frames and an exception thrown
/// in the non-LTO object unwinds through the LTO code, in either order.
#[test]
fn pr_16563_lto_and_non_lto_objects_keep_valid_eh_frame() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let lto = cc(
        &t,
        "g++",
        &["-O0", "-flto", "-fno-fat-lto-objects"],
        "a.cpp",
        "#include <cstdio>\nint thrower(int);\nstruct G { ~G() { std::puts(\"unwound\"); } };\n\
         int main() {\n  try { G g; return thrower(1); } catch (int e) { std::printf(\"caught %d\\n\", e); }\n\
         return 0;\n}\n",
    );
    let plain = cc(
        &t,
        "g++",
        &["-O0"],
        "b.cpp",
        "struct L { ~L(); };\nL::~L() {}\nint thrower(int x) { L l; if (x) throw x + 41; return 0; }\n",
    );
    for (name, inputs) in [("ab", [lto.as_path(), plain.as_path()]), ("ba", [plain.as_path(), lto.as_path()])] {
        let exe = t.path(name);
        let args = ["-O0", "-flto", "-flto-partition=none", "-Wl,--no-demangle"];
        assert_success(&link_with(driver(&t, "g++"), &args, &inputs, &exe));
        let frames = Command::new("readelf").arg("--debug-dump=frames").arg(&exe).output().unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&frames.stdout), String::from_utf8_lossy(&frames.stderr));
        assert!(!text.contains("Warning") && !text.contains("Invalid"), "{name}: {text}");
        let ran = run(&exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "unwound\ncaught 42\n", "{name}");
    }
}

/// PR ld/16569: `--cref` printed demangled names even with `--no-demangle`.
/// Checks the cross-reference table shows the mangled name.
#[test]
fn pr_16569_cref_respects_no_demangle() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let source = "int foo(int a, char b) { return a + b; }\nint main() { return foo(1, 2); }\n";
    let object = cc(&t, "g++", &[], "m.cpp", source);
    let exe = t.path("m");
    let out = link_with(driver(&t, "g++"), &["-Wl,--cref,--no-demangle"], &[&object], &exe);
    assert_success(&out);
    let table = String::from_utf8_lossy(&out.stdout);
    assert!(table.contains("Cross Reference Table"), "{table}");
    assert!(table.lines().any(|l| l.starts_with("_Z3fooic ")), "{table}");
    assert!(!table.contains("foo(int, char)"), "{table}");
}

/// PR ld/16572: GNU ld set the non-standard `EF_ARM_HASENTRY` (0x2) flag on
/// ARM executables with an entry point; it was removed.
/// Checks an ARM executable's `e_flags` lack the bit.
#[test]
fn pr_16572_arm_executable_has_no_hasentry_flag() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "a.s",
        ".text\n.globl _start\n_start: mov r7, #1\n svc #0\n.section .note.GNU-stack,\"\",%progbits\n",
    );
    let exe = t.path("a");
    assert_success(&ld(&["-m", "armelf_linux_eabi"], &[&object], &exe));
    let header = readelf_stdout(&["-h"], &exe);
    let flags = header.lines().find(|l| l.trim_start().starts_with("Flags:")).unwrap_or_else(|| panic!("{header}"));
    let value = flags.split_whitespace().nth(1).unwrap().trim_end_matches(',');
    let value = u32::from_str_radix(value.trim_start_matches("0x"), 16).unwrap();
    assert_eq!(value & 0xff00_0000, 0x0500_0000, "{flags}");
    assert_eq!(value & 2, 0, "EF_ARM_HASENTRY set: {flags}");
}

/// PR ld/16643: on ARM, `-shared --strip-all --gc-sections` hit an assertion
/// when the only reference to a garbage-collected hidden symbol was in a
/// stripped debug section.
/// Checks the link succeeds, keeps `foo`, and leaves no dynamic relocation.
#[test]
fn pr_16643_arm_gc_hidden_symbol_referenced_only_from_stripped_section() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let main = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "main.s",
        "\t.text\n\t.globl foo\n\t.type foo, %function\nfoo:\n\tbx lr\n\t.size foo, . - foo\n",
    );
    let unused = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "unused.s",
        "\t.section .data.unused_item,\"aw\",%progbits\n\t.p2align 2\n\t.global unused_item\n\
         \t.hidden unused_item\n\t.type unused_item, %object\n\t.size unused_item, 4\nunused_item:\n\
         \t.word 1\n\t.section .debug_blah,\"\",%progbits\n\t.word unused_item\n",
    );
    let lib = t.path("lib.so");
    let args = ["-m", "armelf_linux_eabi", "-shared", "--strip-all", "--gc-sections"];
    assert_success(&ld(&args, &[&main, &unused], &lib));
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym.contains(" foo"), "{dynsym}");
    assert!(!dynsym.contains("unused_item"), "{dynsym}");
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(relocs.contains("no relocations"), "{relocs}");
}

/// PR ld/16671: linking a 32-bit ARM object in an AArch64 link crashed GNU
/// ld in the ARM back end's symbol hook.
/// Checks Bald rejects the mix with an ordinary diagnostic.
#[test]
fn pr_16671_arm_object_in_aarch64_link_is_rejected() {
    if !have(&["arm-linux-gnueabihf-as", "aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let arm = gas(&t, "arm-linux-gnueabihf-as", &[], "hw.s", ".text\n.globl _start\n_start: bx lr\n");
    let a64 = gas(&t, "aarch64-linux-gnu-as", &[], "f.s", ".text\n.globl f\nf: ret\n");
    let exe = t.path("x");
    rejected(&ld(&["-m", "aarch64linux"], &[&arm], &exe));
    rejected(&ld(&["-m", "aarch64linux"], &[&a64, &arm], &exe));
    rejected(&ld(&[], &[&a64, &arm], &exe));
}

/// PR ld/16715: on ARM, a PIE that only calls a library function gave the
/// undefined symbol the PLT's address as its value, so a `-Bsymbolic`
/// library's `&function` differed from the executable's.
/// Checks the PIE's import has value 0 and the two pointers compare equal.
#[test]
fn pr_16715_arm_bsymbolic_function_pointer_equality_in_pie() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "shared.c", "void testFunction(void) {}\nvoid *lib_addr(void) { return (void *)&testFunction; }\n");
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nvoid testFunction(void);\nvoid *lib_addr(void);\n\
         int main(void) {\n  testFunction();\n\
         puts((void *)&testFunction == lib_addr() ? \"same\" : \"different\");\n  return 0;\n}\n",
    );
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    for symbolic in ["-Wl,-Bsymbolic", "-Wl,-Bsymbolic-functions"] {
        let mut command = driver(&t, "arm-linux-gnueabihf-gcc");
        command.args(["-fPIC", "-shared", symbolic, "shared.c", "-o"]).arg(t.path("libshared.so"));
        assert_success(&command.output().unwrap());
        let exe = t.path("main");
        let mut command = driver(&t, "arm-linux-gnueabihf-gcc");
        command.args(["-fPIE", "-pie", "main.c", "-L.", "-lshared", rpath.as_str(), "-o"]).arg(&exe);
        assert_success(&command.output().unwrap());
        let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &exe);
        let import = dynsym.lines().find(|l| l.ends_with(" testFunction")).unwrap_or_else(|| panic!("{dynsym}"));
        assert_eq!(import.split_whitespace().nth(1), Some("00000000"), "{import}");
        assert_eq!(b17_qemu_stdout("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe), "same\n", "{symbolic}");
    }
}

/// PR ld/16744: `ld -r -z noexecstack --format=binary` no longer added a
/// `.note.GNU-stack` section to the relocatable output.
/// Checks the note is present and non-executable (and executable with
/// `-z execstack`).
#[test]
fn pr_16744_relocatable_binary_input_gets_gnu_stack_note() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "file.bin", "hello");
    let input = Path::new("file.bin");
    for (flag, exec) in [("noexecstack", false), ("execstack", true)] {
        let out = t.path(&format!("{flag}.o"));
        let mut command = gnu();
        command.current_dir(t.dir.path());
        let result = link_with(command, &["-r", "-m", "elf_x86_64", "-z", flag, "--format=binary"], &[input], &out);
        assert_success(&result);
        let sections = readelf_stdout(&["-SW"], &out);
        let note = sections.lines().find(|l| l.contains(".note.GNU-stack")).unwrap_or_else(|| panic!("{sections}"));
        let flags = note.split_whitespace().rev().nth(3).unwrap();
        assert_eq!(flags.contains('X'), exec, "{flag}: {note}");
        let symbols = readelf_stdout(&["-sW"], &out);
        assert!(symbols.contains("_binary_file_bin_start"), "{symbols}");
    }
}

/// PR ld/16746: a `.gnu.warning.SYM` warning fired for a reference that only
/// existed in the symbol table of an LTO IR object and vanished after LTO.
/// Checks no warning when LTO drops the call, and a warning (not blamed on a
/// "symbol from plugin") when the call remains.
#[test]
fn pr_16746_link_warning_only_for_references_surviving_lto() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let warning = "static const char __evoke_link_warning_foobar[]\n\
                   __attribute__ ((used, section (\".gnu.warning.foobar\\n\\t#\"))) = \"foobar\";\n";
    let warn_only = cc(&t, "gcc", &["-O2"], "a.c", warning);
    let warn_def = cc(&t, "gcc", &["-O2"], "b.c", &format!("{warning}void foobar (void) {{}}\n"));
    let main = |cond: &str| {
        format!(
            "extern void foobar (void);\nint\nmain (int argc, char **argv)\n{{\n\
             if ({cond}__builtin_constant_p (argc))\n    foobar ();\n  return 0;\n}}\n"
        )
    };
    let dropped = cc(&t, "gcc", &["-O2", "-flto"], "c.c", &main(""));
    let kept = cc(&t, "gcc", &["-O2", "-flto"], "d.c", &main("!"));
    let flags = ["-O2", "-flto", "-fuse-linker-plugin"];
    for (inputs, warns) in [
        ([warn_only.as_path(), dropped.as_path()], false),
        ([dropped.as_path(), warn_only.as_path()], false),
        ([warn_def.as_path(), kept.as_path()], true),
        ([kept.as_path(), warn_def.as_path()], true),
    ] {
        let exe = t.path("e");
        let stderr = assert_success(&link_with(driver(&t, "gcc"), &flags, &inputs, &exe));
        assert_eq!(stderr.contains("warning: foobar"), warns, "{inputs:?}: {stderr}");
        assert!(!stderr.contains("symbol from plugin"), "{stderr}");
    }
}

/// PR ld/16756: a `.gnu.warning.foo` warning was attributed to the object
/// defining `foo` (foo.o) instead of the one referencing it.
/// Checks the warning is given in either input order and never blames the
/// defining or the warning object.
#[test]
fn pr_16756_link_warning_not_blamed_on_definition() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = "extern void foo (void);\nint main (void) { foo (); return 0; }\n";
    let main = cc(&t, "gcc", &["-O2", "-g"], "main.c", source);
    let foo = cc(&t, "gcc", &["-O2", "-g"], "foo.c", "void foo (void) { }\n");
    let bar = cc(
        &t,
        "gcc",
        &["-O2", "-g"],
        "bar.c",
        "static const char _evoke_link_warning_foo[]\n  __attribute__ ((used, section (\".gnu.warning.foo\")))\n\
         = \"function foo is deprecated\";\n",
    );
    for inputs in [[main.as_path(), foo.as_path(), bar.as_path()], [main.as_path(), bar.as_path(), foo.as_path()]] {
        let exe = t.path("x");
        let stderr = assert_success(&ld(&["-e", "main"], &inputs, &exe));
        let line = stderr.lines().find(|l| l.contains("function foo is deprecated"));
        let line = line.unwrap_or_else(|| panic!("no warning: {stderr}"));
        assert!(!line.contains("foo.o") && !line.contains("bar.o"), "{line}");
    }
}

/// PR ld/16787: after `ld -r`, an undefined reference was reported with the
/// source location of a different function (the DWARF line info of the
/// combined object was misread).
/// Checks the undefined `udf` is reported at t3.c, not t1.c.
#[test]
fn pr_16787_undefined_reference_after_ld_r_names_right_source() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let t1 = cc(&t, "gcc", &["-g"], "t1.c", "int foobar (void);\nvoid t1 (void) { foobar (); }\n");
    let t3 = cc(&t, "gcc", &["-g"], "t3.c", "void udf (void);\nvoid t3 (void) {\nudf (); }\n");
    let tt = cc(&t, "gcc", &["-g"], "tt.c", "void t1 (void);\nint main (void) { t1 (); return 0; }\n");
    let t2 = cc(
        &t,
        "gcc",
        &["-g"],
        "t2.c",
        "static const char __evoke_link_warning_foobar[]\n\
         __attribute__ ((used, section (\".gnu.warning.foobar\\n\\t#\"))) = \"foobar\";\n\
         int foobar (void) { return 1; }\n",
    );
    let t13 = t.path("t13.o");
    assert_success(&ld(&["-r"], &[&t1, &t3], &t13));
    let exe = t.path("x");
    let stderr = rejected(&link_with(driver(&t, "gcc"), &[], &[&t13, &tt, &t2], &exe));
    let line = stderr.lines().find(|l| l.contains("undefined reference to `udf'"));
    let line = line.unwrap_or_else(|| panic!("{stderr}"));
    assert!(line.contains("t3.c:3"), "{stderr}");
    assert!(!line.contains("t1.c"), "{stderr}");
}

/// PR ld/16790: on PE targets, `ld -v` (or `--version`, `--verbose`) with no
/// inputs created an `a.exe` holding just the default manifest.
/// Checks none of them writes an output file.
#[test]
fn pr_16790_pe_version_query_creates_no_output() {
    let t = TestDir::new();
    for flag in ["-v", "--version", "--verbose"] {
        let out = gnu().args(["-m", "i386pep", flag]).current_dir(t.dir.path()).output().unwrap();
        no_crash(&out);
        if flag != "--verbose" {
            assert_success(&out);
            assert!(String::from_utf8_lossy(&out.stdout).contains("GNU ld"), "{flag}");
        }
        let left: Vec<_> = std::fs::read_dir(t.dir.path()).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert!(left.is_empty(), "{flag} wrote {left:?}");
    }
}
