use super::*;
use bald_test_support_base::elf_tools::compiler_archiver;
use bald_test_support_host_tools::skip_unless;

#[test]
fn clang_raw_bitcode_lto_links_and_inlines() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    // clang -flto emits raw bitcode, which bald hands to LLVMgold.
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    let t = TestDir::new();
    let bdir = bald_as_ld(&t);
    let mk = |name: &str, src: &str| -> PathBuf {
        let o = compile_with(&t, "clang", &["-O2", "-flto"], name, src);
        let bytes = std::fs::read(&o).unwrap();
        assert_eq!(&bytes[..4], b"BC\xc0\xde", "expected raw LLVM bitcode");
        o
    };
    let a = mk("ca.c", "extern int helper(int);\nint compute(int x){ return helper(x) * 2; }\n");
    let b = mk("cb.c", "int helper(int x){ return x + 1; }\n");
    let m = mk(
        "cm.c",
        "#include <stdio.h>\nextern int compute(int);\nint main(void){ printf(\"clto=%d\\n\", compute(20)); return compute(20) - 42; }\n",
    );

    let exe = t.path("clto.out");
    with_bald("clang", &t)
        .arg(format!("-fuse-ld={}", bdir.join("ld").display()))
        .args(["-O2", "-flto", "-o"])
        .arg(&exe)
        .args([&m, &a, &b])
        .checked_as("clang raw-bitcode LTO link");
    let res = run(&exe);
    assert_eq!(String::from_utf8_lossy(&res.stdout), "clto=42\n");
    assert_eq!(res.status.code(), Some(0));

    // compute() and helper() are inlined across modules into main.
    let dis = Command::new("objdump").args(["-d", "--no-show-raw-insn"]).arg(&exe).output().unwrap();
    let text = String::from_utf8_lossy(&dis.stdout);
    let calls_inlinee = text.lines().any(|l| l.contains("call") && (l.contains("<compute>") || l.contains("<helper>")));
    assert!(!calls_inlinee, "LTO should have inlined compute/helper away (no call survives)");
}

#[test]
fn clang_lto_claims_zero_symbol_bitcode() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");

    // LLVMgold may claim an empty module without calling add_symbols; the
    // claim still stands.
    let t = TestDir::new();
    let bdir = bald_as_ld(&t);
    let empty_src = t.path("empty.c");
    let main_src = t.path("main.c");
    std::fs::write(&empty_src, "").unwrap();
    std::fs::write(&main_src, "int main(void) { return 0; }\n").unwrap();

    for mode in ["thin", "full"] {
        let flag = format!("-flto={mode}");
        let empty_obj = t.path(&format!("empty-{mode}.o"));
        let main_obj = t.path(&format!("main-{mode}.o"));
        for (src, obj) in [(&empty_src, &empty_obj), (&main_src, &main_obj)] {
            output_ok(
                Command::new("clang").args(["-O2", &flag, "-c"]).arg(src).arg("-o").arg(obj),
                &format!("clang {mode}-LTO compile"),
            );
            let bytes = std::fs::read(obj).unwrap();
            assert_eq!(&bytes[..4], b"BC\xc0\xde", "expected raw LLVM bitcode");
        }
        let archive = t.path(&format!("libempty-{mode}.a"));
        output_ok(
            Command::new(compiler_archiver("clang")).arg("crs").arg(&archive).arg(&empty_obj),
            &format!("archive {mode}-LTO empty module"),
        );

        let exe = t.path(&format!("empty-{mode}.out"));
        // The empty module as a direct object and as an archive member.
        output_ok(
            with_bald("clang", &t)
                .arg(format!("-fuse-ld={}", bdir.join("ld").display()))
                .args(["-O2", &flag, "-o"])
                .arg(&exe)
                .args([&empty_obj, &main_obj])
                .arg("-Wl,--whole-archive")
                .arg(&archive)
                .arg("-Wl,--no-whole-archive"),
            &format!("clang {mode}-LTO zero-symbol link"),
        );
        assert_eq!(run(&exe).status.code(), Some(0));
    }
}

#[test]
fn hidden_and_localized_lto_definitions_can_specialize() {
    skip_unless!(elf_x86_64_host() && clang_llvmgold_available());
    let t = TestDir::new();
    let bdir = bald_as_ld(&t);
    let command = |args: &[&str], inputs: &[&Path], output: &Path| {
        let mut c = Command::new("clang");
        c.args(args).args(inputs).arg("-o").arg(output);
        let result = c.output().unwrap();
        assert!(result.status.success(), "{c:?}: {}", String::from_utf8_lossy(&result.stderr));
    };
    let source = t.path("private.c");
    let object = t.path("private.o");
    let native_source = t.path("native.c");
    let native = t.path("native.o");
    std::fs::write(&native_source, "int secret(int); int native_answer(void){return secret(8);}").unwrap();
    command(&["-O2", "-fPIC", "-c"], &[&native_source], &native);
    let script = t.write("exports.map", "{ global: answer; native_answer; local: *; };");
    for hidden in [true, false] {
        std::fs::write(
            &source,
            format!(
                "__attribute__((noinline{})) int secret(int x){{return x*x;}} int answer(void){{return secret(7);}}",
                if hidden { ",visibility(\"hidden\")" } else { "" }
            ),
        )
        .unwrap();
        command(&["-O2", "-flto", "-fPIC", "-c"], &[&source], &object);
        let linker = format!("-fuse-ld={}", bdir.join("ld").display());
        let version = format!("-Wl,--version-script={}", script.display());
        for native_root in [false, true] {
            let library = t.path("private.so");
            let mut flags = vec!["-O2", "-flto", "-shared", "-nostdlib", &linker, "-Wl,--no-fork"];
            if !hidden {
                flags.push(&version);
            }
            let mut inputs = vec![object.as_path()];
            if native_root {
                inputs.push(&native);
            }
            command(&flags, &inputs, &library);
            let asm = Command::new("objdump").arg("-d").arg(&library).checked_output();
            let asm = String::from_utf8(asm.stdout).unwrap();
            if native_root {
                assert!(asm.contains("imul"), "{asm}");
            } else {
                assert!(!asm.contains("imul") && asm.contains("$0x31"), "{asm}");
            }
            let caller = t.write(
                "check.c",
                if native_root {
                    "int answer(void),native_answer(void); int main(void){return answer()!=49 || native_answer()!=64;}"
                } else {
                    "int answer(void); int main(void){return answer()!=49;}"
                },
            );
            let executable = t.path("check");
            command(&[], &[&caller, &library], &executable);
            assert_eq!(run(&executable).status.code(), Some(0));
        }
        if hidden {
            let partial = t.path("partial.o");
            command(&["-O2", "-flto", "-nostdlib", "-r", &linker, "-Wl,--no-fork"], &[&object], &partial);
            let symbols = Command::new("nm").arg(&partial).checked_output();
            assert!(String::from_utf8_lossy(&symbols.stdout).contains(" secret"));
        }
    }
}

#[test]
fn mllvm_options_reach_the_elf_lto_backend() {
    skip_unless!(
        elf_x86_64_host() && clang_llvmgold_available(),
        "skipping: x86-64 Linux clang + LLVMgold.so not available"
    );
    let t = TestDir::new();
    let bdir = bald_as_ld(&t);
    let source = t.write("backend.c", "int main(void) { return 0; }\n");
    for mode in ["-flto=full", "-flto=thin"] {
        let exe = t.path("backend.out");
        let link = |option: &str| {
            Command::new("clang")
                .arg(format!("-fuse-ld={}", bdir.join("ld").display()))
                .args([mode, "-Wl,--no-fork,--lto-O0,-mllvm"])
                .arg(format!("-Wl,{option}"))
                .input_output(&source, &exe)
                .output()
                .unwrap()
        };
        assert_success(&link("-enable-machine-outliner=never"));
        assert_eq!(run(&exe).status.code(), Some(0));
        let result = link("-bald-test-unknown-backend-option");
        assert!(!result.status.success());
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains("bald-test-unknown-backend-option"), "{stderr}");
        assert!(stderr.contains("Unknown command line argument"), "{stderr}");
    }
}

#[test]
fn lld_style_lto_options_drive_the_llvm_plugin_bald_finds_itself() {
    skip_unless!(elf_x86_64_host() && clang_llvmgold_available());
    // clang -fuse-ld=lld passes no -plugin, and build systems written for
    // lld pass its own LTO options: bald loads LLVMgold for the bitcode and
    // gives it each option under the plugin's name.
    let t = TestDir::new();
    let compile = compiler(&t, "clang", &["-O2", "-flto=thin"]);
    let a = compile("ta.c", "int helper(int x) { return x * 2; }\n");
    let m = compile(
        "tm.c",
        "#include <stdio.h>\nint helper(int);\nint main(void) { printf(\"%d\\n\", helper(21)); return 0; }\n",
    );
    let cache = t.path("cache");
    let exe = t.path("thin.out");
    Command::new("clang")
        .arg("-flto=thin")
        .arg("-fuse-ld=lld")
        .arg(format!("--ld-path={}", bald_bfd_executable().display()))
        .arg(format!("-Wl,--thinlto-jobs=2,--thinlto-cache-dir={},--lto-O2", cache.display()))
        .output_file(&exe)
        .args([&m, &a])
        .checked_as("clang -fuse-ld=lld ThinLTO link");
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n");
    assert!(std::fs::read_dir(&cache).unwrap().next().is_some(), "no ThinLTO cache entries");
}

#[test]
fn library_calls_lto_adds_follow_driver_policy_while_ir_references_extract() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // Codegen turns the loop into a memset call. GNU ld 2.44 with LLVMgold
    // 18/19 extracts the earlier archive, as a native call to memset would;
    // LLD 23 binds to libc instead (LLD #57207), and Bald follows GNU in both
    // personalities. Either way, the IR's own greet reference extracts its
    // archive member ahead of the shared library defining it.
    let t = TestDir::new();
    let main = compile_with(
        &t,
        "clang",
        &["-O2", "-flto"],
        "main.c",
        "#include <stdio.h>\nchar buf[4096];\nint greet(void);\n\
         __attribute__((noinline)) void clear(char *p, int n) { for (int i = 0; i < n; i++) p[i] = 0; }\n\
         int main(int argc, char **argv) { clear(buf, 1000 + argc); printf(\"done %d %d\\n\", buf[5], greet()); return 0; }\n",
    );
    let mem = compile_with(
        &t,
        "clang",
        &["-O2", "-fno-builtin"],
        "mem.c",
        "#include <stddef.h>\n#include <unistd.h>\n\
         void *memset(void *d, int c, size_t n) { write(1, \"MYMEMSET\\n\", 9); \
         unsigned char *p = d; while (n--) *p++ = (unsigned char)c; return d; }\n",
    );
    let archive_greet = compile_with(&t, "clang", &["-O2"], "ga.c", "int greet(void) { return 2; }\n");
    let shared_greet = compile_with(&t, "clang", &["-O2", "-fPIC"], "gs.c", "int greet(void) { return 1; }\n");
    for (archive, member) in [("libmem.a", &mem), ("libgreet.a", &archive_greet)] {
        Command::new(compiler_archiver("clang")).arg("crs").arg(t.path(archive)).arg(member).checked_output();
    }
    Command::new("clang")
        .args(["-shared", "-o"])
        .arg(t.path("libgreet.so"))
        .arg(&shared_greet)
        .checked_as("shared greet");
    let exe = t.path("libcall.out");
    for lld in [false, true] {
        personality_driver(&t, "clang", lld)
            .args(["-O2", "-flto", "-o"])
            .arg(&exe)
            .arg(&main)
            .arg(t.path("libmem.a"))
            .arg(t.path("libgreet.a"))
            .arg(t.path("libgreet.so"))
            .checked_as("clang LTO link");
        let res = Command::new(&exe).env("LD_LIBRARY_PATH", t.dir.path()).checked_output();
        assert_eq!(String::from_utf8_lossy(&res.stdout), "MYMEMSET\ndone 0 2\n", "lld={lld}");
    }
}

#[test]
fn library_calls_lto_adds_take_an_earlier_archive_member_over_an_as_needed_library() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // Codegen lowers division to __divti3. LLD 23 uses the as-needed DSO;
    // GNU extracts the earlier archive, as Bald does in both personalities
    // (LLD #57207). GNU ld 2.44 then fails: the member's COMDAT bump()::cnt
    // binds to the IR copy LTO had already internalized, an undefined
    // reference. Bald keeps that IR copy global, so the member shares main's
    // counter: its __divti3 adds the second bump() to 21 / 7 and main exits 1.
    let t = TestDir::new();
    t.write("uniq.h", "inline int bump() { static int cnt; return ++cnt; }\n");
    let include = format!("-I{}", t.dir.path().display());
    let main = compile_with(
        &t,
        "clang",
        &["-O2", "-flto", "-xc++", &include],
        "main.cc",
        "#include \"uniq.h\"\nvolatile long long lo = 21, d = 7;\n\
         int main() { bump(); __int128 a = lo, b = d; return a / b == 3 ? 0 : 1; }\n",
    );
    let util = compile_with(
        &t,
        "clang",
        &["-O2", "-xc++", &include],
        "util.cc",
        "#include \"uniq.h\"\nextern \"C\" __int128 __divti3(__int128 a, __int128 b) \
         { return (long long)a / (long long)b + bump(); }\n",
    );
    Command::new(compiler_archiver("clang")).arg("crs").arg(t.path("libutil.a")).arg(&util).checked_output();
    let exe = t.path("divti3.out");
    for lld in [false, true] {
        personality_driver(&t, "clang", lld)
            .args(["-O2", "-flto", "-o"])
            .arg(&exe)
            .arg(&main)
            .arg(t.path("libutil.a"))
            .args(["-Wl,--as-needed", "-lgcc_s", "-Wl,--no-as-needed"])
            .checked_output();
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(1), "lld={lld}");
        assert!(!readelf_stdout(&["-d", "-W"], &exe).contains("[libgcc_s.so.1]"));
    }
}

#[test]
fn a_late_library_call_member_binds_to_the_ir_definitions_it_refers_to() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // Codegen adds the memcpy call, so its member joins after LTO. Only that
    // member refers to `calls` and `hook`: LTO had made them local, and the
    // link failed (a weak reference would have read as null). GNU ld 2.44
    // fails so too; LLD 23 links, taking libc's memcpy.
    let t = TestDir::new();
    let main = compile_with(
        &t,
        "clang",
        &["-O2", "-flto"],
        "main.c",
        "struct big { char b[4096]; } x, y;\nint calls;\nint hook(void) { return 2; }\n\
         __attribute__((noinline)) void copy(struct big *a, struct big *b) { *a = *b; }\n\
         int main(void) { y.b[3] = 5; copy(&x, &y); return x.b[3] == 5 ? calls : 100; }\n",
    );
    let member = compile_with(
        &t,
        "clang",
        &["-O2", "-fno-builtin"],
        "mem.c",
        "extern int calls;\n__attribute__((weak)) int hook(void);\n\
         void *memcpy(void *d, const void *s, unsigned long n) {\n\
         calls += hook ? hook() : 50;\n\
         for (unsigned long i = 0; i < n; i++) ((volatile char *)d)[i] = ((const char *)s)[i];\n\
         return d; }\n",
    );
    let archive = t.path("libmem.a");
    Command::new(compiler_archiver("clang")).arg("crs").arg(&archive).arg(&member).checked_output();
    let exe = t.path("late.out");
    for lld in [false, true] {
        personality_driver(&t, "clang", lld)
            .args(["-O2", "-flto"])
            .output_file(&exe)
            .args([&main, &archive])
            .checked_as("clang LTO link");
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(2), "lld={lld}");
    }
}

#[test]
fn a_library_cannot_use_a_hidden_definition_lto_code_refers_to_weakly() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // LLD 23 refuses each definition. After a weak bitcode reference Bald
    // linked, and the program died loading the library.
    let t = TestDir::new();
    let object = |flags: &[&str], name: &str, source: &str| compile_with(&t, "clang", flags, name, source);
    let library = t.path("libuse.so");
    let user = object(&["-fPIC"], "use.c", "extern int hid;\nint use(void) { return hid; }\n");
    Command::new("clang").args(["-shared", "-o"]).arg(&library).arg(&user).checked_as("library");
    let main = object(&["-O2"], "main.c", "int use(void);\nint main(void) { return use(); }\n");
    let weak = object(
        &["-O2", "-flto"],
        "weak.c",
        "extern int hid __attribute__((weak));\nint zz(void) { return &hid ? hid : 0; }\n",
    );
    let (hidden, common) = (
        "__attribute__((visibility(\"hidden\"))) int hid = 4;\n",
        "__attribute__((visibility(\"hidden\"))) int hid;\n",
    );
    let definitions = [
        object(&["-O2"], "native.c", hidden),
        object(&["-O2", "-flto"], "ir.c", hidden),
        object(&["-fcommon"], "common.c", common),
        object(&["-fcommon", "-flto"], "ir_common.c", common),
    ];
    let exe = t.path("hidden.out");
    let link = |definition: Option<&PathBuf>| {
        personality_driver(&t, "clang", true)
            .args(["-O2", "-flto"])
            .output_file(&exe)
            .args([&main, &weak])
            .args(definition)
            .arg(&library)
            .output()
            .unwrap()
    };
    for definition in &definitions {
        let output = link(Some(definition));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("hid"), "{definition:?}: {stderr}");
    }
    // With no definition the weak reference still lets the link succeed.
    let output = link(None);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

#[test]
fn lto_objects_take_the_first_ir_files_place_in_constructor_order() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // GNU ld adds the plugin's objects where the first claimed file was, so
    // its constructors run in that file's turn; lld appends them. Bald did
    // either, depending on whether an IR definition tied a later native one.
    let t = TestDir::new();
    let bdir = bald_as_ld(&t);
    let ctor = |name: &str| {
        format!("#include <stdio.h>\n__attribute__((constructor)) static void c(void) {{ puts(\"{name}\"); }}\n")
    };
    let native =
        |name: &str, extra: &str| compile_with(&t, "clang", &["-O2"], &format!("{name}.c"), &(ctor(name) + extra));
    let n0 = native("n0", "");
    let n2 = native("n2", "__attribute__((weak)) int x(void) { return 2; }\n");
    let main = native("main", "int x(void);\nint main(void) { printf(\"x=%d\\n\", x()); return 0; }\n");
    for (name, extra, x) in [("tie", "__attribute__((weak)) int x(void) { return 1; }\n", 1), ("lone", "", 2)] {
        let ir = compile_with(&t, "clang", &["-O2", "-flto"], &format!("{name}.c"), &(ctor("ir") + extra));
        let exe = t.path(&format!("{name}.out"));
        with_bald("clang", &t)
            .arg(format!("-fuse-ld={}", bdir.join("ld").display()))
            .args(["-O2", "-flto", "-o"])
            .arg(&exe)
            .args([&n0, &ir, &n2, &main])
            .checked_as("clang LTO link");
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), format!("n0\nir\nn2\nmain\nx={x}\n"), "{name}");
    }
}

fn clang_object(t: &TestDir, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let src = t.path(&format!("{name}.c"));
    let obj = t.path(&format!("{name}.o"));
    std::fs::write(&src, source).unwrap();
    output_ok(Command::new("clang").args(flags).arg("-c").arg(&src).arg("-o").arg(&obj), &format!("clang {name}"));
    obj
}

#[test]
fn bitcode_only_links_take_elf_from_the_emulation_or_ld_lld() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // Nothing but bitcode names a format, yet `-m elf_x86_64` (what clang
    // passes) and the name ld.lld both say ELF, as they do to ld.lld.
    let t = TestDir::new();
    let one = clang_object(&t, "one", "int two(void); int one(void){return two();}", &["-flto"]);
    let two = clang_object(&t, "two", "int two(void){return 2;}", &["-flto"]);
    let lld = bald_as(t.dir.path(), "ld.lld");
    // Windows' name, which lld reads without its `.exe`, in any case.
    let lld_exe = bald_as(t.dir.path(), "ld.lld.EXE");
    for (name, program, extra) in [
        ("emulation", bald_bfd_executable(), &["-m", "elf_x86_64"][..]),
        ("ld-lld", lld.clone(), &[][..]),
        ("ld-lld-exe", lld_exe.clone(), &[][..]),
    ] {
        let out = t.path(&format!("{name}.o"));
        output_ok(Command::new(&program).args(extra).arg("-r").arg(&one).arg(&two).arg("-o").arg(&out), name);
        let symbols = readelf_stdout(&["-sW"], &out);
        assert!(symbols.lines().any(|line| line.contains("FUNC") && line.ends_with(" one")), "{name}: {symbols}");
    }
}

#[test]
fn foreign_target_bitcode_is_refused_before_codegen() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // ld.lld refuses bitcode for another target up front. Compiled first,
    // riscv64 ends LLVM in a fatal error, and both leave LLVM's temporary
    // object behind.
    let t = TestDir::new();
    let main = clang_object(&t, "main", "int f(void); int main(void){return f();}", &[]);
    let temporaries = t.path("tmp");
    std::fs::create_dir(&temporaries).unwrap();
    for target in ["aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let foreign = clang_object(&t, target, "int f(void){return 1;}", &["-flto", &format!("--target={target}")]);
        let output = bald_ld()
            .env("TMPDIR", &temporaries)
            .arg(&main)
            .input_output(&foreign, t.path("foreign.out"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{target}: linked");
        assert!(
            stderr.contains(&format!("{target}.o: LLVM bitcode for ")) && stderr.contains("is incompatible with"),
            "{target}: {stderr}"
        );
        let left: Vec<_> = std::fs::read_dir(&temporaries).unwrap().flatten().map(|entry| entry.file_name()).collect();
        assert!(left.is_empty(), "{target}: left {left:?}");
    }
}

#[test]
fn gcc_ir_offered_to_llvmgold_names_the_plugin_it_needs() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    // clang hands bald LLVMgold, which declines GCC's IR: the error names
    // what would compile it, not a missing LTO capability.
    let t = TestDir::new();
    let gcc_ir = compile_with(&t, "gcc", &["-flto"], "gcc-ir.c", "int main(void){return 0;}\n");
    let output = Command::new("clang")
        .arg(format!("--ld-path={}", bald_bfd_executable().display()))
        .arg("-flto")
        .input_output(&gcc_ir, t.path("gcc-ir.out"))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("liblto_plugin") && !stderr.contains("does not run LTO"), "{stderr}");
}

/// Foreign-target bitcode from an archive member or `--start-lib` is
/// refused once it is extracted, as ld.lld refuses it ("libga.a(ga.bc) is
/// incompatible with c.o"); it was compiled for its own target, and the
/// error named LLVM's temporary object. A member nothing extracts is never
/// compiled, and the link succeeds, as with ld.bfd.
#[test]
fn foreign_target_bitcode_is_refused_once_extracted() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    skip_unless!(clang_llvmgold_available(), "skipping: clang + LLVMgold.so not available");
    let t = TestDir::new();
    let main = clang_object(&t, "c", "int f(void); int main(void){return f();}", &[]);
    let foreign = &["-flto", "--target=aarch64-linux-gnu"];
    let ga = clang_object(&t, "ga", "int f(void){return 1;}", foreign);
    let gb = clang_object(&t, "gb", "int g(void){return 2;}", foreign);
    let native = clang_object(&t, "f", "int f(void){return 0;}", &[]);
    for (archive, member) in [("libga.a", &ga), ("libgb.a", &gb)] {
        Command::new(compiler_archiver("clang")).arg("crs").arg(t.path(archive)).arg(member).checked_output();
    }
    let link = |args: &[&std::ffi::OsStr]| {
        bald_ld().arg(&main).args(args).arg("-o").arg(t.path("foreign.out")).output().unwrap()
    };
    let archive = t.path("libga.a");
    for (args, name) in [
        (vec![archive.as_os_str()], "libga.a(ga.o)"),
        (vec!["--start-lib".as_ref(), ga.as_os_str(), "--end-lib".as_ref()], "ga.o"),
    ] {
        let output = link(&args);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{name}: linked");
        assert!(
            stderr.contains(&format!("{name}: LLVM bitcode for ")) && stderr.contains("is incompatible with"),
            "{name}: {stderr}"
        );
    }
    let unused = t.path("libgb.a");
    let output = link(&[native.as_os_str(), unused.as_os_str()]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

#[test]
fn bitcode_from_a_newer_llvm_links_with_that_llvms_plugin() {
    skip_unless!(elf_x86_64_host(), "skipping: host cannot assemble/run x86-64 Linux ELF");
    let Some(llvm) = bald_test_support_lto::newer::NewerLlvm::find() else {
        return;
    };
    // LLVM reads bitcode from its own release or an older one. As GNU ld,
    // clang hands bald its own LLVMgold; as ld.lld it hands none, so the
    // producer's release is found through clang-<major> on PATH.
    let t = TestDir::new();
    let gnu = bald_as_ld(&t);
    let lld = t.path("lld-bin");
    std::fs::create_dir_all(&lld).unwrap();
    bald_as(&lld, "ld.lld");
    let path = llvm.path_with_versioned_clang(&t.path("versioned"));
    t.write("m.c", "#include <stdio.h>\nint lib(int);\nint main(void){ printf(\"%d\\n\", lib(40)); return 0; }\n");
    t.write(
        "l.c",
        "__attribute__((noinline)) int helper(int x){ return x + 2; }\nint lib(int x){ return helper(x); }\n",
    );
    for mode in ["-flto=full", "-flto=thin"] {
        let objects: Vec<_> = ["m", "l"]
            .iter()
            .map(|name| {
                let object = t.path(&format!("{name}{mode}.o"));
                Command::new(llvm.tool("clang"))
                    .args(["-O2", mode, "-c"])
                    .input_output(t.path(&format!("{name}.c")), &object)
                    .checked_as("newer clang -flto -c");
                object
            })
            .collect();
        let link = |driver: &str, dir: &Path, path: &std::ffi::OsStr, verbose: bool, objects: &[PathBuf]| {
            let exe = t.path(&format!("{driver}{mode}.out"));
            let mut command = Command::new(llvm.tool("clang"));
            command
                .env("PATH", path)
                .arg(format!("-fuse-ld={driver}"))
                .arg(format!("-B{}", dir.display()))
                .arg(mode)
                .args(objects)
                .output_file(&exe);
            if verbose {
                command.arg("-Wl,--verbose");
            }
            (command.output().unwrap(), exe)
        };
        for (driver, dir) in [("bfd", &gnu), ("lld", &lld)] {
            let (output, exe) = link(driver, dir, &path, driver == "lld", &objects);
            assert_success(&output);
            assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n");
            if driver == "lld" {
                let stderr = String::from_utf8_lossy(&output.stderr);
                assert!(stderr.contains(&format!("LLVM {} bitcode: using", llvm.major)), "{stderr}");
            }
        }
        // Bitcode from the system clang beside it, in either order, and
        // from an archive member: the newest producer decides.
        if Command::new("clang").arg("--version").output().is_ok() {
            let older = t.path(&format!("m-system{mode}.o"));
            Command::new("clang")
                .args(["-O2", mode, "-c"])
                .input_output(t.path("m.c"), &older)
                .checked_as("system clang -flto -c");
            let archive = t.path(&format!("l{mode}.a"));
            Command::new(llvm.tool("llvm-ar")).arg("crs").arg(&archive).arg(&objects[1]).checked_output();
            for mixed in [
                vec![older.clone(), objects[1].clone()],
                vec![objects[1].clone(), older.clone()],
                vec![older.clone(), archive],
            ] {
                let (output, exe) = link("lld", &lld, &path, false, &mixed);
                assert_success(&output);
                assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "42\n");
            }
        }
        // Where no LLVM that new is installed, the error says what to do.
        if !llvm.installed_where_bald_looks() {
            let older_only = llvm.path_without_newer_clang(&t.path("older-only"));
            let (output, _) = link("lld", &lld, &older_only, false, &objects);
            assert!(!output.status.success());
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                stderr.contains(&format!(
                    "LLVM {0} wrote this bitcode, which needs LLVMgold.so from LLVM {0} or newer",
                    llvm.major
                )) && stderr.contains("set BALD_LLVM_PLUGIN"),
                "{stderr}"
            );
        }
    }
}
