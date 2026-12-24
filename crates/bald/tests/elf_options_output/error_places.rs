#![cfg(target_os = "linux")]
//! Errors name the input, and where they can the section, function and
//! source line, that is at fault.
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use bald_test_support_dynamic::elf_dynamic::clang_llvmgold_available;

/// Compile `source` as `name.c` to `name.o` in the test's directory.
fn compile(t: &TestDir, compiler: &str, name: &str, source: &str, flags: &[&str]) {
    let input = format!("{name}.c");
    t.write(&input, source);
    let output = format!("{name}.o");
    command_in(compiler, t.dir.path()).args(flags).args(["-c", &input, "-o", &output]).checked_as("compile");
}

/// What a link that must fail prints.
fn refused(t: &TestDir, flavor: &str, args: &[&str]) -> String {
    let command = ["-flavor", flavor, "-o", "out"];
    let output = uncached_in(bald_bfd_executable(), t.dir.path()).args(command).args(args).output().unwrap();
    assert!(!output.status.success(), "{flavor} {args:?} should fail");
    String::from_utf8(output.stderr).unwrap()
}

#[test]
fn a_damaged_shared_library_is_named() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "start", "void _start(void) {}\n", &[]);
    compile(&t, "cc", "library", "int f(void) { return 1; }\n", &["-fPIC"]);
    command_in("cc", t.dir.path()).args(["-shared", "-nostdlib", "library.o", "-o", "lib.so"]).checked_as("link");
    let mut bytes = std::fs::read(t.path("lib.so")).unwrap();
    bytes[32..40].copy_from_slice(&0xffff_ffff_u64.to_le_bytes());
    std::fs::write(t.path("lib.so"), bytes).unwrap();
    for flavor in ["ld.lld", "ld.bfd"] {
        let stderr = refused(&t, flavor, &["start.o", "lib.so"]);
        assert!(stderr.contains("lib.so: program headers out of bounds"), "{flavor}: {stderr}");
    }
}

#[test]
fn damaged_bitcode_is_named() {
    let Some(t) = TestDir::x86_64() else { return };
    if !clang_llvmgold_available() {
        eprintln!("skipping: clang + LLVMgold.so not available");
        return;
    }
    compile(&t, "clang", "start", "void _start(void) {}\n", &["-flto"]);
    compile(&t, "clang", "damaged", "int f(void) { return 1; }\n", &["-flto"]);
    let bytes = std::fs::read(t.path("damaged.o")).unwrap();
    // Cut in a block, which bald reads, and in the header, which the plugin
    // refuses without a file name.
    for length in [bytes.len() / 2, 8] {
        std::fs::write(t.path("damaged.o"), &bytes[..length]).unwrap();
        for flavor in ["ld.lld", "ld.bfd"] {
            let stderr = refused(&t, flavor, &["start.o", "damaged.o"]);
            assert!(stderr.contains("damaged.o: "), "{flavor} {length}: {stderr}");
        }
    }
}

/// Only one input need disagree with `-m`: it is the one to name.
#[test]
fn an_input_the_emulation_rules_out_is_named() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "start", "void _start(void) {}\n", &[]);
    for flavor in ["ld.lld", "ld.bfd"] {
        let stderr = refused(&t, flavor, &["-m", "elf_i386", "start.o"]);
        assert!(stderr.contains("the -m emulation names X86, but start.o is X86_64"), "{stderr}");
    }
}

/// A relocation the output cannot hold, found while scanning and while
/// writing: GNU ld and lld both say where it is.
#[test]
fn refused_relocations_name_their_section_line_and_function() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = "extern int far;\nint get(void) {\n  return far; }\nvoid _start(void) { get(); }\n";
    compile(&t, "cc", "far", source, &["-g", "-O0", "-fno-pic", "-mcmodel=small", "-fno-asynchronous-unwind-tables"]);
    for (args, needle) in
        [(["--defsym=far=0x7fff00000000", "far.o"], "out of range"), (["-shared", "far.o"], "against `far`")]
    {
        for flavor in ["ld.lld", "ld.bfd"] {
            let stderr = refused(&t, flavor, &args);
            assert!(stderr.contains("far.o:(.text+0x") && stderr.contains(needle), "{flavor} {args:?}: {stderr}");
            assert!(stderr.contains("\n>>> referenced by far.c:3"), "{flavor} {args:?}: {stderr}");
            assert!(stderr.contains("\n>>>               far.o:(get)"), "{flavor} {args:?}: {stderr}");
        }
    }
}

/// lld 23 prints each definition's line and function.
#[test]
fn duplicate_definitions_name_their_lines() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "one", "int twice(void) {\n  return 1; }\nvoid _start(void) {}\n", &["-gdwarf-4"]);
    compile(&t, "cc", "two", "\n\nint twice(void) { return 2; }\n", &["-gdwarf-4"]);
    let stderr = refused(&t, "ld.lld", &["one.o", "two.o"]);
    let expected = "duplicate symbol: twice\n>>> defined at one.c:1\n>>>            one.o:(twice)\n\
                    >>> defined at two.c:3\n>>>            two.o:(twice)\n";
    assert!(stderr.contains(expected), "{stderr}");
}

/// A symbol only link-time optimized code needs: the compiled object has
/// the lines, and each personality reports it like any other.
#[test]
fn undefined_symbols_of_bitcode_name_their_lines() {
    let Some(t) = TestDir::x86_64() else { return };
    if !clang_llvmgold_available() {
        eprintln!("skipping: clang + LLVMgold.so not available");
        return;
    }
    let source = "int missing(int);\nint call(int x) {\n  return missing(x) + 1; }\nvoid _start(void) { call(1); }\n";
    compile(&t, "clang", "user", source, &["-flto", "-g", "-O0"]);
    let stderr = refused(&t, "ld.lld", &["user.o"]);
    assert!(stderr.contains("undefined symbol: missing\n>>> referenced by user.c:3"), "{stderr}");
    assert!(stderr.contains("out.lto.o:(call)\n"), "{stderr}");
    let stderr = refused(&t, "ld.bfd", &["user.o"]);
    assert!(stderr.contains(": in function `call':\n"), "{stderr}");
    assert!(stderr.contains("user.c:3:(.text") && stderr.contains("): undefined reference to `missing'"), "{stderr}");
}

/// An import whose references the image cannot satisfy names them.
#[test]
fn refused_imports_name_their_references() {
    let Some(t) = TestDir::x86_64() else { return };
    let library = "__asm__(\".data\\n.globl untyped\\nuntyped: .quad 1\\n.text\");\n";
    compile(&t, "cc", "library", library, &["-fPIC"]);
    let user = "extern int untyped;\nint get(void) {\n  return untyped; }\nvoid _start(void) { get(); }\n";
    compile(&t, "cc", "user", user, &["-gdwarf-4", "-O0", "-fno-pic"]);
    command_in("cc", t.dir.path()).args(["-shared", "-nostdlib", "library.o", "-o", "lib.so"]).checked_as("link");
    let stderr = refused(&t, "ld.lld", &["user.o", "lib.so"]);
    assert!(stderr.contains("`untyped'"), "{stderr}");
    assert!(stderr.contains("\n>>> referenced by user.c:3\n>>>               user.o:(get)"), "{stderr}");
}

/// RISC-V line tables compute addresses with ADD and SUB relocations, and
/// its code and AArch64's holds local labels that are no function.
#[test]
fn undefined_references_of_risc_code_name_their_line_and_function() {
    let source = "int missing(int);\nint value;\nint call(int x) {\n  value = x;\n  return missing(x) + 1; }\n\
                  void _start(void) {\n  call(1); }\n";
    for triple in ["riscv64-linux-gnu", "aarch64-linux-gnu"] {
        let compiler = format!("{triple}-gcc");
        if !bald_test_support_base::elf_tools::available(&compiler) {
            eprintln!("skipping: no {triple} cross compiler");
            continue;
        }
        let t = TestDir::new();
        compile(&t, &compiler, "user", source, &["-g", "-O0", "-fno-pic", "-ffreestanding"]);
        let stderr = refused(&t, "ld.bfd", &["user.o"]);
        assert!(stderr.contains("user.o: in function `call':\n"), "{triple}: {stderr}");
        assert!(stderr.contains("user.c:5:(.text+0x"), "{triple}: {stderr}");
        let stderr = refused(&t, "ld.lld", &["user.o"]);
        assert!(stderr.contains("referenced by user.c:5"), "{triple}: {stderr}");
    }
}

/// GNU ld takes a kept local label for the function, except on RISC-V, but
/// never a hidden local symbol without a type and size.
#[test]
fn undefined_references_name_the_labels_that_gnu_ld_names() {
    let source = "__asm__(\".text\\n.globl _start\\n_start: .long 0\\n.Lkept: .long 0\\n\"\n\
                  \".hidden unnamed\\nunnamed: .long 0\\n.long missing\\n\");\n";
    for (triple, function) in [
        ("x86_64-linux-gnu", ".Lkept"),
        ("aarch64-linux-gnu", ".Lkept"),
        ("loongarch64-linux-gnu", ".Lkept"),
        ("riscv64-linux-gnu", "_start"),
    ] {
        let compiler = format!("{triple}-gcc");
        if !bald_test_support_base::elf_tools::available(&compiler) {
            eprintln!("skipping: no {triple} compiler");
            continue;
        }
        let t = TestDir::new();
        compile(&t, &compiler, "labels", source, &["-Wa,-L"]);
        let stderr = refused(&t, "ld.bfd", &["labels.o"]);
        assert!(stderr.contains(&format!("labels.o: in function `{function}':\n")), "{triple}: {stderr}");
    }
}

/// Nor does it name a compiler's label in a function whose lines or bytes
/// hold the reference.
#[test]
fn undefined_references_name_the_function_around_a_label() {
    // Without lines, bytes of the function found last still belong to it.
    let bytes = "__asm__(\".text\\n.globl f\\n.type f,%function\\nf: .long missing\\n.Lkept: .long missing\\n\"\n\
                 \".size f,.-f\\n\");\n";
    let source = "extern int m(int); extern int v;\n\
                  static int __attribute__((noinline)) st(int x) { return m(x) + v; }\n\
                  int __attribute__((noinline)) f(int x) { for (int i = 0; i < x; i++) x += m(i); return st(x) * 2; }\n\
                  int _start(int x) { return f(x); }\n";
    for triple in ["x86_64-linux-gnu", "aarch64-linux-gnu", "loongarch64-linux-gnu", "riscv64-linux-gnu"] {
        let compiler = format!("{triple}-gcc");
        if !bald_test_support_base::elf_tools::available(&compiler) {
            eprintln!("skipping: no {triple} compiler");
            continue;
        }
        for (source, flags, named) in
            [(source, &["-O2", "-g", "-Wa,-L"][..], &["st", "f"][..]), (bytes, &["-Wa,-L"], &["f"])]
        {
            let t = TestDir::new();
            compile(&t, &compiler, "labels", source, flags);
            let stderr = refused(&t, "ld.bfd", &["labels.o"]);
            let functions: Vec<_> =
                stderr.split("in function `").skip(1).map(|rest| rest.split_once('\'').unwrap().0).collect();
            assert_eq!(functions, named, "{triple} {flags:?}: {stderr}");
        }
    }
}

/// Each relocation that cannot be applied is an error, up to `--error-limit`.
/// The parts of a relaxed TLS sequence, which only fail alone, are not.
#[test]
fn every_refused_relocation_is_reported() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = "extern int far1, far2;\nstatic __thread int local;\nint *tls(void) {\n  return &local; }\n\
                  int one(void) {\n  __asm__(\"movl $far1, %eax\"); return 0; }\n\
                  int two(void) {\n  __asm__(\"movl $far2, %eax\"); return 0; }\nvoid _start(void) {}\n";
    compile(&t, "cc", "far", source, &["-g", "-O0", "-fPIC", "-ftls-model=global-dynamic"]);
    let far = ["--defsym=far1=0x7fff00000000", "--defsym=far2=0x7fff00000000"];
    for args in [&[far[0], far[1], "far.o"][..], &["-shared", "far.o"][..]] {
        for flavor in ["ld.lld", "ld.bfd"] {
            let stderr = refused(&t, flavor, args);
            assert_eq!(stderr.matches(">>> referenced by").count(), 2, "{flavor} {args:?}: {stderr}");
            let (one, two) = (stderr.find("far.o:(one)").unwrap(), stderr.find("far.o:(two)").unwrap());
            assert!(one < two, "{flavor} {args:?}: {stderr}");
        }
        let stderr = refused(&t, "ld.lld", &[args, &["--error-limit=1"]].concat());
        assert_eq!(stderr.matches(">>> referenced by").count(), 1, "{args:?}: {stderr}");
        assert!(stderr.contains("too many errors emitted, stopping now"), "{args:?}: {stderr}");
    }
}

/// Undefined symbols come in the order of their first references, so
/// `--error-limit` keeps the first ones.
#[test]
fn undefined_symbols_are_reported_in_reference_order() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = "void u2(void), u10(void), u1(void);\nvoid _start(void) { u2(); u10(); u1(); }\n";
    compile(&t, "cc", "calls", source, &["-O0"]);
    for flavor in ["ld.lld", "ld.bfd"] {
        let stderr = refused(&t, flavor, &["calls.o"]);
        let order: Vec<_> = ["u2", "u10", "u1"].iter().map(|name| stderr.find(name).unwrap()).collect();
        assert!(order.is_sorted(), "{flavor}: {stderr}");
    }
    let stderr = refused(&t, "ld.lld", &["--error-limit=2", "calls.o"]);
    assert!(stderr.contains("symbol: u10") && !stderr.contains("symbol: u1\n"), "{stderr}");
}

/// ld.lld demangles the symbol and the function, unless told not to.
#[test]
fn refused_relocations_demangle_their_names() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = "extern int far __asm__(\"_ZN1n3farE\");\nint get(void) __asm__(\"_ZN1n3getEv\");\n\
                  int get(void) {\n  return far; }\nvoid _start(void) { get(); }\n";
    compile(&t, "cc", "far", source, &["-O0", "-fno-pic", "-mcmodel=small"]);
    for args in [&["--defsym=_ZN1n3farE=0x7fff00000000", "far.o"][..], &["-shared", "far.o"][..]] {
        let stderr = refused(&t, "ld.lld", args);
        assert!(stderr.contains("`n::far`") && stderr.contains("far.o:(n::get())"), "{args:?}: {stderr}");
        let stderr = refused(&t, "ld.lld", &[args, &["--no-demangle"]].concat());
        assert!(stderr.contains("`_ZN1n3farE`") && stderr.contains("far.o:(_ZN1n3getEv)"), "{args:?}: {stderr}");
    }
}

/// `--noinhibit-exec` makes these errors warnings, about the same places.
#[test]
fn recovered_relocations_name_their_places() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = "extern int far;\nint get(void) {\n  return far; }\nvoid _start(void) { get(); }\n";
    compile(&t, "cc", "far", source, &["-g", "-O0", "-fno-pic", "-mcmodel=small"]);
    for flavor in ["ld.lld", "ld.bfd"] {
        let args = ["-flavor", flavor, "--noinhibit-exec", "--defsym=far=0x7fff00000000", "far.o", "-o", "out"];
        let output = uncached_in(bald_bfd_executable(), t.dir.path()).args(args).output().unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{flavor}: {stderr}");
        assert_eq!(stderr.matches("far.o:(.text+0x").count(), 1, "{flavor}: {stderr}");
        assert!(stderr.contains("\n>>> referenced by far.c:3"), "{flavor}: {stderr}");
    }
}

/// Each function has a section of its own. Reading the object's line table
/// again for each of them took minutes.
#[test]
fn many_refused_sections_are_reported_in_order() {
    const FUNCTIONS: usize = 20_000;
    let Some(t) = TestDir::x86_64() else { return };
    let functions: String = (0..FUNCTIONS).map(|n| format!("int f{n}(void) {{ return far; }}\n")).collect();
    let flags = ["-g", "-O0", "-fno-pic", "-mcmodel=small", "-ffunction-sections", "-fno-asynchronous-unwind-tables"];
    compile(&t, "cc", "far", &format!("extern int far;\n{functions}"), &flags);
    let far = ["-e", "0", "--defsym=far=0x7fff00000000", "far.o"];
    for flavor in ["ld.lld", "ld.bfd"] {
        for recovered in [false, true] {
            let mode = if recovered { "--noinhibit-exec" } else { "--error-limit=0" };
            let args = ["-flavor", flavor, "-o", "out", mode];
            let start = std::time::Instant::now();
            let output = uncached_in(bald_bfd_executable(), t.dir.path()).args(args).args(far).output().unwrap();
            let elapsed = start.elapsed();
            let stderr = String::from_utf8(output.stderr).unwrap();
            assert_eq!(output.status.success(), recovered, "{flavor} {mode}: {stderr}");
            let lines: Vec<usize> = (stderr.lines())
                .filter_map(|line| line.strip_prefix(">>> referenced by far.c:")?.split(' ').next()?.parse().ok())
                .collect();
            assert!(lines.iter().copied().eq(2..FUNCTIONS + 2), "{flavor} {mode}: {} lines", lines.len());
            assert!(elapsed < std::time::Duration::from_secs(60), "{flavor} {mode}: {elapsed:?}");
        }
    }
}

#[test]
fn a_cut_off_archive_member_is_named() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "start", "void _start(void) {}\n", &[]);
    compile(&t, "cc", "a_member_with_a_long_name", "int f(void) { return 1; }\n", &[]);
    for (archive, member) in [("short.a", "start.o"), ("long.a", "a_member_with_a_long_name.o")] {
        command_in("ar", t.dir.path()).args(["rcs", archive, member]).checked_as("archive");
        let bytes = std::fs::read(t.path(archive)).unwrap();
        std::fs::write(t.path(archive), &bytes[..bytes.len() - 100]).unwrap();
        for flavor in ["ld.lld", "ld.bfd"] {
            let stderr = refused(&t, flavor, &["start.o", archive]);
            assert!(stderr.contains(&format!("{archive}({member}): member data")), "{flavor}: {stderr}");
        }
    }
}

/// The search for the relocation applies a part of them at a time, beside words
/// that the loader fills in.
#[test]
fn refused_relocations_beside_dynamic_words_are_named() {
    let Some(t) = TestDir::x86_64() else { return };
    t.write(
        "words.s",
        ".globl _start, g, far\n.hidden far\n_start: nop\n.data\n.balign 8\n.quad g\n.quad g + 8\n\
         .hword far - .\n.balign 8\n.quad g\ng: .quad 0\n.hword far - .\n\
         .section .far, \"aw\", %nobits\n.space 0x100000\nfar: .space 8\n",
    );
    let args = ["-target", "aarch64-linux-gnu", "-c", "words.s", "-o", "words.o"];
    command_in("clang", t.dir.path()).args(args).checked_as("assemble");
    for flavor in ["ld.lld", "ld.bfd"] {
        for kind in ["-shared", "-pie", "-static"] {
            let stderr = refused(&t, flavor, &["-m", "aarch64linux", "words.o", kind]);
            for place in ["words.o:(.data+0x10)", "words.o:(.data+0x28)"] {
                assert!(stderr.contains(place) && stderr.contains("out of range"), "{flavor} {kind}: {stderr}");
            }
        }
    }
}

/// An error in a script that only the layout finds, and a file that it asks for.
#[test]
fn late_script_errors_name_the_script() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "start", "void _start(void) {}\n", &[]);
    t.write("symbol.t", "/* y = gone; */\nx = 1;\ny = gone + 1;\n");
    t.write("section.t", "SECTIONS {\n  .text : { *(.text) y = gone; } }\n");
    t.write("input.t", "INPUT(gone.o)\n");
    for flavor in ["ld.lld", "ld.bfd"] {
        for (args, place) in [
            (&["start.o", "-T", "symbol.t"][..], "symbol.t:3: "),
            (&["start.o", "symbol.t"][..], "symbol.t:3: "),
            (&["start.o", "-T", "section.t"][..], "section.t:2: "),
        ] {
            let stderr = refused(&t, flavor, args);
            assert!(stderr.contains(place) && stderr.contains("`gone`"), "{flavor} {args:?}: {stderr}");
        }
    }
    for args in [&["start.o", "input.t"][..], &["start.o", "-T", "input.t"][..]] {
        let stderr = refused(&t, "ld.lld", args);
        assert!(stderr.contains("input.t: cannot open gone.o"), "{args:?}: {stderr}");
    }
}

#[test]
fn invalid_option_values_name_their_option() {
    let Some(t) = TestDir::x86_64() else { return };
    compile(&t, "cc", "start", "void _start(void) {}\n", &[]);
    for flavor in ["ld.lld", "ld.bfd"] {
        for (args, option) in [
            (&["--defsym", "foo"][..], "--defsym foo: "),
            (&["-Ttext=zz"][..], "-Ttext=zz: "),
            (&["-Tdata", "zz"][..], "-Tdata zz: "),
            (&["--section-start=.t=zz"][..], "--section-start=.t=zz: "),
        ] {
            let stderr = refused(&t, flavor, &[&["start.o"], args].concat());
            assert!(stderr.contains(option), "{flavor} {args:?}: {stderr}");
        }
    }
}
