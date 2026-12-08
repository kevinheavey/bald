//! Batch b12: GNU ld PRs 12455-12760.

use super::*;

/// `<driver> <args...> -o <out>` run inside the test directory.
fn b12_drive(t: &TestDir, compiler: &str, args: &[&str], out: &Path) -> Output {
    driver(t, compiler).args(args).arg("-o").arg(out).output().unwrap()
}

/// Does `gcc -m32` link a program (32-bit C library present)?
fn b12_have_m32(t: &TestDir) -> bool {
    let probe = t.path("probe32.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    if !link_with(driver(t, "gcc"), &["-m32"], &[&probe], &t.path("probe32")).status.success() {
        eprintln!("skipping: no i386 C library");
        return false;
    }
    true
}

/// `ar rcs <archive> <members>` in the test directory.
fn b12_archive(t: &TestDir, name: &str, members: &[&Path]) -> PathBuf {
    let archive = t.path(name);
    checked(Command::new("ar").arg("rcs").arg(&archive).args(members));
    archive
}

/// The ELF entry point address of `image`.
fn b12_entry(image: &Path) -> u64 {
    let header = readelf_ok(&["-h"], image);
    let line = header.lines().find(|line| line.contains("Entry point address:")).unwrap();
    let value = line.split_whitespace().last().unwrap();
    u64::from_str_radix(value.trim_start_matches("0x"), 16).unwrap()
}

/// The value `nm` gives the defined symbol `name` in `image`, if any.
fn b12_symbol(image: &Path, name: &str) -> Option<u64> {
    nm(&[], image).lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() == 3 && fields[2] == name && fields[1] != "U")
            .then(|| u64::from_str_radix(fields[0], 16).unwrap())
    })
}

/// PR ld/12496: with LTO, a libcall (`__udivdi3`) that only appears after
/// code generation, with an LTO archive defining it inside `--start-group`,
/// made ld scan the archive twice and fail with "could not read symbols: Bad
/// value".
/// Checks the i386 link succeeds and the program runs with a working division.
#[test]
fn pr_12496_lto_libcall_with_lto_archive_in_group() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    if !b12_have_m32(&t) {
        return;
    }
    let main = cc(
        &t,
        "gcc",
        &["-m32", "-flto"],
        "main.c",
        "int main (int argc, char **argv)\n{\n  return (int) ((unsigned long long) argc / argv[0][0]);\n}\n",
    );
    let div = cc(
        &t,
        "gcc",
        &["-m32", "-flto"],
        "div.c",
        "unsigned long long\n__udivdi3 (unsigned long long n, unsigned long long d)\n{\n  return n + d;\n}\n",
    );
    let lib = b12_archive(&t, "libdiv.a", &[&div]);
    let exe = t.path("prog");
    let args = ["-m32", "-flto", "-Wl,--start-group", main.to_str().unwrap(), lib.to_str().unwrap(), "-Wl,--end-group"];
    assert_success(&b12_drive(&t, "gcc", &args, &exe));
    // argv[0] is an absolute path starting with '/' (47): 1 / 47 is 0 with a
    // real division, 1 + 47 with the archive's stand-in; both are linked code.
    let code = Command::new(&exe).output().unwrap().status.code();
    assert!(matches!(code, Some(0 | 48)), "{code:?}");
}

/// PR ld/12507: with LTO and `-nostdlib`, ld told the plugin `_start` (and
/// an `--entry` symbol) was only referenced from IR, so LTO dropped it and the
/// program lost its entry point.
/// Checks `_start` and an `--entry=my_entry` function survive LTO and are the
/// entry point, with no "cannot find entry symbol" warning.
#[test]
fn pr_12507_lto_keeps_entry_symbol_with_nostdlib() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let prog = cc(&t, "gcc", &["-O2", "-flto"], "prog.c", "void _start (void) { for (;;); }\n");
    let entry = cc(&t, "gcc", &["-O2", "-flto"], "entry.c", "void my_entry (void) { for (;;); }\n");
    for (object, symbol, extra) in [(&prog, "_start", None), (&entry, "my_entry", Some("-Wl,--entry=my_entry"))] {
        let exe = t.path(symbol);
        let mut args = vec!["-O2", "-flto", "-nostdlib", "-static", object.to_str().unwrap()];
        args.extend(extra);
        let stderr = assert_success(&b12_drive(&t, "gcc", &args, &exe));
        assert!(!stderr.contains("cannot find entry symbol"), "{stderr}");
        let value = b12_symbol(&exe, symbol).unwrap_or_else(|| panic!("{symbol} dropped:\n{}", nm(&[], &exe)));
        assert_eq!(b12_entry(&exe), value, "{symbol}");
    }
}

/// PR ld/12524: with `OUTPUT_FORMAT(binary)` a COMMON variable that the script
/// did not place was silently dropped and its accesses got displacement 0
/// (an ELF output gave a "discarded section" error).
/// Checks the same script is rejected for binary output too, and that with
/// `*(COMMON)` in `.bss` both stores address the variable after the code.
#[test]
fn pr_12524_binary_output_common_symbol() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "test.s",
        ".text\n.globl main\nmain:\n movl $1, global(%rip)\n movl $2, global(%rip)\n ret\n.comm global,4,4\n",
    );
    let script = |bss: &str| {
        format!(
            "OUTPUT_FORMAT(binary);\nSECTIONS {{\n .text ALIGN(0) : SUBALIGN(0) {{ *(.text) }} =0x90\n\
             .data : {{ *(.data) }} =0x90\n .rodata : {{ *(.rodata*) }} =0x90\n .bss : {{ {bss} }} =0x90\n\
             /DISCARD/ : {{ *(*) }}\n}}\n"
        )
    };
    write(&t, "test.ld", &script("*(.bss)"));
    let bad_script = t.path("test.ld");
    let stderr = rejected(&ld(&["-N", "-S", "-T", bad_script.to_str().unwrap()], &[&object], &t.path("bad.bin")));
    assert!(stderr.contains("global") && stderr.contains("discarded"), "{stderr}");
    write(&t, "common.ld", &script("*(.bss) *(COMMON)"));
    let image = t.path("good.bin");
    let common_script = t.path("common.ld");
    assert_success(&ld(&["-N", "-S", "-T", common_script.to_str().unwrap()], &[&object], &image));
    let bytes = std::fs::read(&image).unwrap();
    // 21 bytes of code, `global` at 0x18: rip-relative displacements 0x18 - 10
    // and 0x18 - 20.
    assert_eq!(&bytes[..2], &[0xc7, 0x05], "{bytes:02x?}");
    assert_eq!(&bytes[2..6], &[0x0e, 0, 0, 0], "{bytes:02x?}");
    assert_eq!(&bytes[12..16], &[0x04, 0, 0, 0], "{bytes:02x?}");
}

/// PR ld/12557: with LTO and `--as-needed`, a library needed only by another
/// shared library (which does not list it in DT_NEEDED) was dropped after the
/// plugin's rescan, giving "undefined reference" errors from that library.
/// Checks `main.o(IR) --as-needed -lfoo -lx` (and the libraries named twice)
/// keeps both libraries and the program runs.
#[test]
fn pr_12557_lto_as_needed_keeps_library_needed_by_shared_library() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let x = cc(&t, "gcc", &["-fPIC"], "x.c", "int x = 20;\n");
    let foo_source = "#include <stdio.h>\nextern int x;\nvoid foo (void) { printf (\"%d\\n\", x); }\n";
    let foo = cc(&t, "gcc", &["-fPIC"], "foo.c", foo_source);
    let main_source = "extern void foo (void);\nint main (void) { foo (); return 0; }\n";
    let main = cc(&t, "gcc", &["-O2", "-flto"], "main.c", main_source);
    assert_success(&ld(&["-shared"], &[&x], &t.path("libx.so")));
    assert_success(&ld(&["-shared"], &[&foo], &t.path("libfoo.so")));
    let main = main.to_str().unwrap();
    let once = ["-O2", "-flto", "-Wl,--as-needed", main, "-L.", "-lfoo", "-lx"];
    let twice = ["-O2", "-flto", "-Wl,--as-needed", main, "-L.", "-lfoo", "-lx", "-lm", "-lfoo", "-lx"];
    for args in [&once[..], &twice[..]] {
        let exe = t.path("m");
        assert_success(&b12_drive(&t, "gcc", args, &exe));
        let dynamic = readelf_ok(&["-dW"], &exe);
        assert!(dynamic.contains("[libfoo.so]") && dynamic.contains("[libx.so]"), "{args:?}: {dynamic}");
        let result = run_with_library_path(&exe, t.dir.path());
        assert_eq!(String::from_utf8_lossy(&result.stdout), "20\n", "{args:?}: {result:?}");
    }
}

/// PR ld/12562: an LTO archive member pulled in only by `--entry=toupper`
/// inside `--start-group` made ld read the archive's symbols twice and fail
/// with "could not read symbols: Bad value".
/// Checks the link succeeds and `toupper` is kept as the entry point.
#[test]
fn pr_12562_lto_archive_member_extracted_by_entry_in_group() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let member = cc(&t, "gcc", &["-flto"], "toupper.c", "int toupper (int c)\n{\n  return c;\n}\n");
    let lib = b12_archive(&t, "libxxx.a", &[&member]);
    let exe = t.path("prog");
    let group = "-Wl,--entry=toupper,--start-group";
    let args = ["-flto", "-O2", "-nostdlib", group, lib.to_str().unwrap(), "-Wl,--end-group"];
    let stderr = assert_success(&b12_drive(&t, "gcc", &args, &exe));
    assert!(!stderr.contains("cannot find entry symbol"), "{stderr}");
    let value = b12_symbol(&exe, "toupper").unwrap_or_else(|| panic!("{}", nm(&[], &exe)));
    assert_eq!(b12_entry(&exe), value);
}

/// PR ld/12564: LTO links with COMMON variables warned "alignment N of symbol
/// `buf5' in ...ltrans.o is smaller than M in ....o.ironly", comparing the
/// real definition against ld's internal IR placeholder.
/// Checks an LTO link of `-fcommon` arrays gives no alignment warning and the
/// program works.
#[test]
fn pr_12564_lto_commons_give_no_ironly_alignment_warning() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-flto", "-fcommon"];
    let data = cc(
        &t,
        "gcc",
        &flags,
        "a.c",
        "char buf1[20];\nchar buf5[20] __attribute__ ((aligned (8)));\nchar buf7[3];\nshort s[3];\n",
    );
    let main = cc(
        &t,
        "gcc",
        &flags,
        "m.c",
        "#include <string.h>\nextern char buf1[20], buf5[20], buf7[3];\nextern short s[3];\n\
         int main (void) { memcpy (buf5, \"abcdefghijklmnop\", 17); buf1[0] = buf5[3]; buf7[2] = 1; s[2] = 2;\n\
         return buf1[0] == 'd' && buf7[2] + s[2] == 3 ? 0 : 1; }\n",
    );
    let exe = t.path("t");
    let args = ["-O2", "-flto", "-fcommon", data.to_str().unwrap(), main.to_str().unwrap()];
    let stderr = assert_success(&b12_drive(&t, "gcc", &args, &exe));
    assert!(!stderr.contains("alignment") && !stderr.contains("ironly"), "{stderr}");
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/12595: on s390x, calling an STT_GNU_IFUNC function from a non-PIC
/// executable (ET_EXEC) aborted ld in `elf_s390_finish_dynamic_symbol`.
/// Checks the executable links and both the call and a data pointer reach
/// the selected implementation under qemu.
#[test]
fn pr_12595_s390x_ifunc_in_non_pic_executable() {
    if !have(&["s390x-linux-gnu-gcc", "qemu-s390x-static"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-fno-pic"];
    let main = cc(
        &t,
        "s390x-linux-gnu-gcc",
        &flags,
        "2.c",
        "#include <stdio.h>\nextern int gnu_ifunc (void);\nint (*p) (void) = gnu_ifunc;\n\
         int main (void) { printf (\"%d %d\\n\", gnu_ifunc (), p ()); return 0; }\n",
    );
    let ifunc = cc(
        &t,
        "s390x-linux-gnu-gcc",
        &flags,
        "3.c",
        "static int impl (void) { return 42; }\nasm (\".type gnu_ifunc, @gnu_indirect_function\");\n\
         int (*gnu_ifunc (void)) (void) { return impl; }\n",
    );
    let exe = t.path("t");
    assert_success(&link_with(driver(&t, "s390x-linux-gnu-gcc"), &["-no-pie"], &[&main, &ifunc], &exe));
    assert!(readelf_ok(&["-h"], &exe).contains("EXEC"));
    let result = qemu_run("qemu-s390x-static", "/usr/s390x-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "42 42\n", "{result:?}");
}

/// PR ld/12613: invalid bytes >= 0x80 in a linker script overflowed the
/// buffer used to print them as `\ooo` (a sign-extended char printed as
/// `\37777777600`).
/// Checks such bytes are reported as three-digit octal escapes and the link
/// still succeeds.
#[test]
fn pr_12613_script_high_bytes_reported_without_overflow() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".globl _start\n_start: ret\n");
    let script = t.path("bad.ld");
    let mut bytes = b"SECTIONS { . = 0x1000 ".to_vec();
    bytes.extend([0x80, 0xff, 0x7f, 0x01]);
    bytes.extend(b" ; .text : { *(.text) } }\n");
    std::fs::write(&script, bytes).unwrap();
    let stderr = assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &t.path("a.out")));
    assert!(stderr.contains("\\200") && stderr.contains("\\377"), "{stderr}");
    assert!(!stderr.contains("37777777"), "{stderr}");
}

/// PR ld/12614: MinGW: with `main.o -( libfoo.dll.a test.o -)`, the jump stub
/// for `foo` (referenced only by test.o, read after the import library) was
/// left out, so test.o's call went nowhere.
/// Checks the PE image defines both `foo` and `bar` thunks (`jmp *__imp_`) and
/// imports both from foo.dll.
#[test]
fn pr_12614_mingw_import_stub_for_reference_inside_group() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-dlltool"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "x86_64-w64-mingw32-gcc";
    let main_source = "void test (void);\nvoid bar (void);\nvoid mainCRTStartup (void) { test (); bar (); }\n";
    let main = cc(&t, gcc, &["-O2"], "main.c", main_source);
    let test = cc(&t, gcc, &["-O2"], "test.c", "void foo (void);\nvoid test (void) { foo (); }\n");
    write(&t, "foo.def", "LIBRARY foo.dll\nEXPORTS\nfoo\nbar\n");
    let lib = t.path("libfoo.dll.a");
    checked(
        Command::new("x86_64-w64-mingw32-dlltool")
            .arg("--input-def")
            .arg(t.path("foo.def"))
            .arg("--output-lib")
            .arg(&lib),
    );
    let exe = t.path("bad.exe");
    let (main, lib, test) = (main.to_str().unwrap(), lib.to_str().unwrap(), test.to_str().unwrap());
    let args = ["-m", "i386pep", "-e", "mainCRTStartup", main, "-(", lib, test, "-)"];
    assert_success(&link_with(gnu(), &args, &[], &exe));
    let disassembly = objdump(&["-d"], &exe);
    for name in ["foo", "bar"] {
        let stub = disassembly.split(&format!("<{name}>:\n")).nth(1).unwrap_or_else(|| panic!("{disassembly}"));
        let first = stub.lines().next().unwrap();
        assert!(first.contains("jmp    *"), "{name}: {first}");
    }
    let imports = objdump(&["-p"], &exe);
    assert!(imports.contains("DLL Name: foo.dll"), "{imports}");
    for name in ["foo", "bar"] {
        assert!(imports.lines().any(|line| line.trim_end().ends_with(&format!(" {name}"))), "{name}: {imports}");
    }
}

/// PR ld/12654: in an i386 PIE, R_386_TLS_LDO_32 from local-dynamic TLS code
/// was resolved wrongly, so the program accessed the wrong address.
/// Checks a `-ftls-model=local-dynamic -fPIC` object linked `-pie` reads back
/// the stored TLS value.
#[test]
fn pr_12654_i386_local_dynamic_tls_in_pie() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    if !b12_have_m32(&t) {
        return;
    }
    let object = cc(
        &t,
        "gcc",
        &["-m32", "-O0", "-fPIC", "-ftls-model=local-dynamic"],
        "t.c",
        "#include <stdio.h>\nstatic __thread int a;\nstatic int *c;\n\
         int main (void) { a = 2; c = &a; printf (\"c=%d\\n\", *c); return 0; }\n",
    );
    assert!(readelf_ok(&["-rW"], &object).contains("R_386_TLS_LDO_32"));
    let exe = t.path("t");
    assert_success(&link_with(driver(&t, "gcc"), &["-m32", "-pie"], &[&object], &exe));
    let result = run(&exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "c=2\n", "{result:?}");
}

/// PR ld/12672: with LTO, a call created only during code generation (a
/// vectorized math routine from `-mveclibabi`) that a non-LTO static archive
/// defines was left undefined; the archive had already been scanned.
/// Checks `vmldSin2` is pulled from `libvm.a` after LTO and the program uses it.
#[test]
fn pr_12672_lto_late_libcall_resolved_from_static_archive() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O3", "-ffast-math", "-mveclibabi=svml"];
    let loop_source = "#include <math.h>\ndouble in[256], out[256];\n\
                       void f (void) { for (int i = 0; i < 256; i++) out[i] = sin (in[i]); }\n";
    let native = cc(&t, "gcc", &flags, "probe.c", loop_source);
    if !nm(&[], &native).contains("vmldSin2") {
        eprintln!("skipping: gcc does not vectorize sin with -mveclibabi=svml");
        return;
    }
    let lto_flags = ["-O3", "-ffast-math", "-mveclibabi=svml", "-flto"];
    let a = cc(&t, "gcc", &lto_flags, "a.c", loop_source);
    let main = cc(
        &t,
        "gcc",
        &lto_flags,
        "m.c",
        "extern void f (void);\nextern double in[256], out[256];\n\
         int main (void) { in[3] = 1.0; f (); return out[3] == 2.0 ? 0 : 1; }\n",
    );
    let vector = cc(
        &t,
        "gcc",
        &["-O2"],
        "v.c",
        "typedef double v2df __attribute__ ((vector_size (16)));\nv2df vmldSin2 (v2df x) { return x + x; }\n",
    );
    b12_archive(&t, "libvm.a", &[&vector]);
    let exe = t.path("t");
    let mut args = lto_flags.to_vec();
    args.extend([main.to_str().unwrap(), a.to_str().unwrap(), "-L.", "-lvm", "-lm"]);
    assert_success(&b12_drive(&t, "gcc", &args, &exe));
    assert!(b12_symbol(&exe, "vmldSin2").is_some(), "{}", nm(&[], &exe));
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/12696: `g++ -flto -r -nostdlib` (an LTO relocatable link of C++ with
/// vtables and COMDATs) failed with the BFD linker.
/// Checks the relocatable link succeeds and its output links into a program
/// that runs.
#[test]
fn pr_12696_lto_relocatable_cxx_link() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let source = "struct Foo { virtual ~Foo(); };\nstruct Bar:public Foo { Bar() { } };\nvoid Func() { new Bar(); }\n";
    let object = cc(&t, "g++", &["-O2", "-flto"], "pr12696-1.cc", source);
    let partial = t.path("pr12696-1r.o");
    let args = ["-O2", "-flto", "-fuse-linker-plugin", "-r", "-nostdlib", object.to_str().unwrap()];
    assert_success(&b12_drive(&t, "g++", &args, &partial));
    assert!(readelf_ok(&["-h"], &partial).contains("REL (Relocatable file)"));
    let main = cc(
        &t,
        "g++",
        &["-O2"],
        "m.cc",
        "struct Foo { virtual ~Foo(); };\nFoo::~Foo() {}\nvoid Func();\nint main() { Func(); return 7; }\n",
    );
    let exe = t.path("prog");
    let args = ["-O2", "-flto", partial.to_str().unwrap(), main.to_str().unwrap()];
    assert_success(&b12_drive(&t, "g++", &args, &exe));
    assert_eq!(run(&exe).status.code(), Some(7));
}

/// PR ld/12726: assignments to `.` relative to an output section's start
/// (`. = (0x6770 - start);`) between aligned input sections were evaluated in
/// the wrong phase during relaxation, failing with "cannot move location
/// counter backwards".
/// Checks the SeaBIOS-style layout links and each input section lands at the
/// assigned address.
#[test]
fn pr_12726_section_relative_dot_assignments_between_aligned_inputs() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let mut source = String::from(".text\n.globl _start\n_start: ret\n");
    for name in ["a", "b", "c"] {
        source.push_str(&format!(
            ".section .rodata.{name},\"a\"\n.p2align 2\n.globl l{name}\nl{name}:\n.ascii \"{}\"\n",
            name.repeat(14)
        ));
    }
    let object = gas(&t, "as", &["--32"], "code32seg.s", &source);
    write(
        &t,
        "layout.lds",
        "SECTIONS\n{\n  seg_start = 0x61f8 ;\n  .seg seg_start : {\n    . = ( 0x61f8 - seg_start ) ;\n\
         *(.text)\n    . = ( 0x6770 - seg_start ) ;\n    *(.rodata.a)\n    . = ( 0x6780 - seg_start ) ;\n\
         *(.rodata.b)\n    . = ( 0x6790 - seg_start ) ;\n    *(.rodata.c)\n  }\n  /DISCARD/ : { *(*) }\n}\n",
    );
    let exe = t.path("rom32seg.o");
    let script = t.path("layout.lds");
    assert_success(&ld(&["-m", "elf_i386", "-T", script.to_str().unwrap()], &[&object], &exe));
    for (name, address) in [("_start", 0x61f8), ("la", 0x6770), ("lb", 0x6780), ("lc", 0x6790)] {
        assert_eq!(b12_symbol(&exe, name), Some(address), "{name}");
    }
}

/// PR ld/12758: an LTO archive member (`memcmp`) referenced by a regular
/// object, inside `--start-group`, made ld re-add the archive's members after
/// the plugin ran and crash or fail ("Bad value").
/// Checks the link succeeds and `memcmp` comes from the archive.
#[test]
fn pr_12758_lto_archive_in_group_referenced_by_regular_object() {
    if !elf_x86_64_host() || !have(&["gcc", "as", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let regular = gas(&t, "as", &[], "pr12758a.s", "\t.text\n\t.globl foo\nfoo:\n\t.dc.a memcmp\n");
    let member = cc(
        &t,
        "gcc",
        &["-O2", "-flto", "-ffat-lto-objects"],
        "pr12758b.c",
        "#include <string.h>\n\nint memcmp (const void *cs, const void *ct, size_t count)\n{\n\
         const unsigned char *su1, *su2;\n int res = 0;\n\n\
         for (su1 = cs, su2 = ct; 0 < count; ++su1, ++su2, count--)\n\
         if ((res = *su1 - *su2) != 0)\n   break;\n return res;\n}\n",
    );
    let lib = b12_archive(&t, "libpr12758.a", &[&member]);
    let exe = t.path("pr12758.exe");
    let args = [
        "-no-pie",
        "-O2",
        "-Wl,-e,foo",
        "-nostdlib",
        "-flto",
        "-fuse-linker-plugin",
        regular.to_str().unwrap(),
        "-Wl,--start-group",
        lib.to_str().unwrap(),
        "-Wl,--end-group",
    ];
    assert_success(&b12_drive(&t, "gcc", &args, &exe));
    let symbols = nm(&[], &exe);
    assert!(symbols.lines().any(|line| line.ends_with(" T memcmp")), "{symbols}");
}

/// PR ld/12760: an LTO archive member carrying a `.gnu.warning.bar` section,
/// in `--start-group`, crashed ld when it issued the warning for the call from
/// a regular object.
/// Checks the link succeeds, warns "Bad bar" and links `bar`.
#[test]
fn pr_12760_lto_archive_with_gnu_warning_section() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let caller = cc(&t, "gcc", &["-g", "-O0"], "pr12760a.c", "extern void bar ();\n\nvoid\nfoo ()\n{\n  bar ();\n}\n");
    let member = cc(
        &t,
        "gcc",
        &["-flto", "-O2"],
        "pr12760b.c",
        "void bar (void) {}\nstatic const char __warn_bar[]\n\
         __attribute__ ((used, section (\".gnu.warning.bar\"))) = \"Bad bar\";\n",
    );
    let lib = b12_archive(&t, "libpr12760.a", &[&member]);
    let exe = t.path("pr12760.exe");
    let args = [
        "-O2",
        "-Wl,-e,foo",
        "-nostdlib",
        "-flto",
        "-fuse-linker-plugin",
        caller.to_str().unwrap(),
        "-Wl,--start-group",
        lib.to_str().unwrap(),
        "-Wl,--end-group",
    ];
    let stderr = assert_success(&b12_drive(&t, "gcc", &args, &exe));
    assert!(stderr.contains("warning") && stderr.contains("Bad bar"), "{stderr}");
    assert!(b12_symbol(&exe, "bar").is_some(), "{}", nm(&[], &exe));
}
