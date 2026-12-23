use super::*;
use bald_test_support_base::elf_tools::compiler_archiver;
use bald_test_support_host_tools::skip_unless;

fn gcc_lto_host() -> bool {
    bald_test_support_dynamic::prerequisites::runtime_host(
        glibc_static_available,
        "skipping: glibc static not installed",
    )
}

fn archive(t: &TestDir, name: &str, members: &[&Path]) -> PathBuf {
    let path = t.path(name);
    Command::new("ar").arg("rc").arg(&path).args(members).checked_output();
    path
}

#[test]
fn gcc_offload_without_host_lto_keeps_native_definitions_and_adds_device_objects() {
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let bin = bald_as_ld(&t);
    // Let GCC's real plugin write the offload list. Stand in for the
    // accelerator toolchain, so the test needs neither mkoffload nor a GPU.
    let wrapper = t.write(
        "bdir/lto-wrapper",
        r#"#!/bin/sh
set -eu
list=$(sed -n 's/^-foffload-objects=//p' "${1#@}")
test "$(head -n 1 "$list")" = 1
cp registration.o generated.o
echo "$PWD/generated.o"
"#,
    );
    std::fs::set_permissions(&wrapper, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let host = |name, symbol| {
        let src = format!(
            r#"__asm__(".pushsection .gnu.offload_lto_.opts,\"e\"\n.byte 0\n.popsection");
int {symbol}(void) {{ return 40; }}"#
        );
        compile_with(&t, "gcc", &[], name, &src)
    };
    let chosen = host("chosen.c", "chosen");
    let unused = host("unused.c", "unused");
    let library = archive(&t, "libhost.a", &[&unused, &chosen]);
    compile_with(&t, "gcc", &[], "registration.c", "int registration(void) { return 2; }");
    let main = compile_with(
        &t,
        "gcc",
        &[],
        "main.c",
        "int chosen(void), registration(void); int main(void) { return chosen() + registration() != 42; }",
    );
    for (input, mode) in [(&chosen, None), (&library, None), (&library, Some("-fuse-ld=lld"))] {
        let exe = t.path("t.out");
        Command::new("gcc")
            .current_dir(t.path("."))
            .args(mode)
            .arg("-B")
            .arg(&bin)
            .args([&main, input])
            .output_file(&exe)
            .checked_as("GCC host and device link");
        assert!(run(&exe).status.success());
    }
}

#[test]
fn ir_strong_references_extract_after_codegen_weakens_them() {
    // main declares the names weak, file1 references them strongly: GCC's
    // merged module keeps only weak references, yet the IR's strong ones
    // extract the archive member, as in GNU ld.
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let ir = compiler(&t, "gcc", &["-O1", "-flto"]);
    let main = ir(
        "main.c",
        r#"#include <stdio.h>
int file1(void);
__attribute__((weak)) int s1(void); extern int s1_v __attribute__((weak));
int main(void) {
  printf("file1=%d\n", file1());
  printf("s1=%d %d\n", s1 ? s1() : -1, &s1_v ? s1_v : -1);
  return 0;
}
"#,
    );
    let file1 = ir("f1.c", "int s1(void); extern int s1_v;\nint file1(void) { return s1() * 1000 + s1_v; }\n");
    let file0 = compile_with(
        &t,
        "gcc",
        &["-O1"],
        "f0.c",
        "__attribute__((weak)) int s1_v = 2; __attribute__((weak)) int s1(void) { return 2; }\n",
    );
    let lib = archive(&t, "libz.a", &[&file0]);
    let exe = t.path("weakened.out");
    driver_output(&t, "gcc", &["-flto", "-Wl,--gc-sections"], &exe).args([&main, &file1, &lib]).checked_as("LTO link");
    let res = run(&exe);
    assert_eq!(String::from_utf8_lossy(&res.stdout), "file1=2002\ns1=2 2\n");
}

#[test]
fn gcc_ir_members_with_several_symbol_tables_extract_for_each() {
    // `ld -r` of two GCC IR objects keeps a `.gnu.lto_.symtab` for each.
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let ir = compiler(&t, "gcc", &["-O2", "-flto"]);
    let a = ir("a.c", "int first(void) { return 1; }\n");
    let b = ir("b.c", "int second(void) { return 2; }\n");
    let main =
        ir("m.c", "#include <stdio.h>\nint second(void);\nint main(void) { printf(\"%d\\n\", second()); return 0; }\n");
    let combined = t.path("cat.o");
    Command::new("ld").arg("-r").arg(&a).arg(&b).output_file(&combined).checked_as("ld -r");
    let lib = archive(&t, "l.a", &[&combined]);
    let exe = t.path("second.out");
    driver_output(&t, "gcc", &["-O2", "-flto"], &exe).args([&main, &lib]).checked_as("LTO link");
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "2\n");
}

#[test]
fn plugin_pass_through_libraries_add_no_unneeded_dt_needed() {
    // GCC's plugin passes -lgcc_s back; nothing here needs it.
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let main = compile_with(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "m.c",
        "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n",
    );
    let exe = t.path("needed.out");
    driver_output(&t, "gcc", &["-O2", "-flto"], &exe).arg(&main).checked_as("LTO link");
    let dynamic = readelf_stdout(&["-dW"], &exe);
    assert!(!dynamic.contains("libgcc_s"), "{dynamic}");
    assert!(dynamic.contains("libc.so"), "{dynamic}");
}

#[test]
fn exclude_libs_hides_symver_aliases_of_gcc_ir() {
    // GCC's IR symbol table omits `.symver` aliases. GNU ld tells the
    // plugin an excluded archive's definitions are IR-only, so they and
    // their aliases are gone.
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let member = compile_with(
        &t,
        "gcc",
        &["-O2", "-flto", "-fPIC"],
        "s.c",
        "__asm__(\".symver impl_v1,api@VER_1\");\n\
         int impl_v1(void) { return 1; }\nint api(void) { return 2; }\n",
    );
    let lib = archive(&t, "l.a", &[&member]);
    let map = t.write("v.map", "VER_1 { global: *; };\nVER_2 { global: api; } VER_1;\n");
    let so = t.path("o.so");
    with_bald("gcc", &t)
        .args(["-O2", "-flto", "-shared", "-Wl,--whole-archive"])
        .arg(&lib)
        .args(["-Wl,--no-whole-archive", "-Wl,--exclude-libs,ALL"])
        .arg(format!("-Wl,--version-script={}", map.display()))
        .output_file(&so)
        .checked_as("LTO shared link");
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &so);
    for name in ["api", "impl_v1"] {
        assert!(
            !symbols
                .lines()
                .any(|line| line.contains(" FUNC ") && line.split_whitespace().last().unwrap().starts_with(name)),
            "{symbols}"
        );
    }
}

#[test]
fn a_library_cannot_use_an_excluded_archives_ir_common() {
    // GNU ld 2.44: "hidden symbol `n' in ... is referenced by DSO". Bald
    // refused an initialized definition, but let a COMMON through, and the
    // loader then found no `n` for the library.
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let library = compile_with(&t, "gcc", &["-fPIC"], "l.c", "extern int n; int lib(void) { return n; }\n");
    let so = t.path("libl.so");
    Command::new("gcc").arg("-shared").arg(&library).output_file(&so).checked_as("shared library");
    let source = "extern int n; int get(void), lib(void); int main(void) { return get() + lib() + n; }\n";
    let main = compile_with(&t, "gcc", &["-O2", "-fno-pie"], "m.c", source);
    for (name, definition) in [("common.c", "int n;"), ("data.c", "int n = 1;")] {
        let flags = ["-O2", "-flto", "-fcommon", "-fno-pie"];
        let member = compile_with(&t, "gcc", &flags, name, &format!("{definition} int get(void) {{ return n; }}\n"));
        let lib = archive(&t, &format!("{name}.a"), &[&member]);
        let output = with_bald("gcc", &t)
            .args(["-O2", "-flto", "-no-pie", "-Wl,--exclude-libs,ALL", "-Wl,--no-as-needed"])
            .args([&main, &lib, &so])
            .output_file(t.path("x.out"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("'n'") && stderr.contains("referenced by DSO"), "{stderr}");
    }
}

#[test]
fn equal_weak_ir_definitions_go_to_the_first_extracted_member() {
    skip_unless!(elf_x86_64_host() && clang_llvmgold_available());
    // f1 is extracted first (for file1), then f0 (for dep): f1's pick wins,
    // although f0 comes first in the archive.
    let t = TestDir::new();
    let ir = compiler(&t, "clang", &["-O2", "-flto"]);
    let f0 = ir("f0.c", "__attribute__((weak)) int pick(void) { return 0; }\nint dep(void) { return 100; }\n");
    let f1 = ir(
        "f1.c",
        "__attribute__((weak)) int pick(void) { return 1; }\n\
         int dep(void);\nint file1(void) { return dep(); }\n",
    );
    let main = ir(
        "m.c",
        "#include <stdio.h>\nint file1(void);\n__attribute__((weak)) int pick(void);\n\
         int main(void) { printf(\"%d %d\\n\", file1(), pick()); return 0; }\n",
    );
    let lib = t.path("l.a");
    Command::new(compiler_archiver("clang")).arg("rcs").arg(&lib).args([&f0, &f1]).checked_as("LLVM archive");
    let exe = t.path("pick.out");
    Command::new("clang")
        .arg("-flto")
        .arg(format!("--ld-path={}", bald_bfd_executable().display()))
        .output_file(&exe)
        .args([&main, &lib])
        .checked_as("clang LTO link");
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "100 1\n");
}

#[test]
fn ld_lld_defsym_and_script_assignments_preempt_ir_definitions() {
    skip_unless!(elf_x86_64_host() && clang_llvmgold_available());
    let t = TestDir::new();
    let ir = compiler(&t, "clang", &["-O2", "-flto"]);
    let f = ir("f.c", "int foo(void) { return 1; }\nint bar(void) { return 2; }\n");
    let main =
        ir("m.c", "#include <stdio.h>\nint foo(void);\nint main(void) { printf(\"%d\\n\", foo()); return 0; }\n");
    let lld = bald_as(t.dir.path(), "ld.lld");
    let script = t.write("s.lds", "foo = bar;\n");
    for (name, option) in
        [("defsym", "-Wl,--defsym,foo=bar".to_string()), ("script", format!("-Wl,{}", script.display()))]
    {
        let exe = t.path(&format!("{name}.out"));
        output_ok(
            Command::new("clang")
                .args(["-flto", "-fuse-ld=lld"])
                .arg(format!("--ld-path={}", lld.display()))
                .arg(option)
                .output_file(&exe)
                .args([&main, &f]),
            name,
        );
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "2\n", "{name}");
    }
}

#[test]
fn plugin_libraries_follow_a_positional_bstatic() {
    // No leading -static, but -Bstatic is in effect at the end of the line
    // (as GCC's -static passes it on some targets): GNU ld adds the
    // plugin's -lc as libc.a, not libc.so.
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let main = compile_with(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "m.c",
        "char buf[4096];\nint main(int c, char **v) {\n\
         for (int i = 0; i < 4096; i++) buf[i] = c;\n  return buf[100] + 2;\n}\n",
    );
    let exe = t.path("bstatic.out");
    let out = driver_output(&t, "gcc", &["-O2", "-flto", "-no-pie", "-static-libgcc"], &exe)
        .arg(&main)
        .args(["-Wl,-Bstatic", "-Wl,--trace"])
        .checked_as("LTO link");
    let trace = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    assert!(trace.contains("libc.a"), "{trace}");
    assert!(!trace.contains(".so"), "{trace}");
    let program = readelf_stdout(&["-lW"], &exe);
    assert!(!program.contains("INTERP"), "{program}");
    assert_eq!(run(&exe).status.code(), Some(3));
}

#[test]
fn ld_lld_compiles_gcc_ir_through_the_drivers_plugin() {
    // LLD ignores -plugin, but slim GCC IR has no machine code: bald compiles
    // it with the plugin the driver named, not by asking a `gcc` on PATH
    // (here there is none, as when the build used a gcc outside PATH).
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let located = |tool: &str| {
        let out = Command::new("sh").args(["-c", &format!("command -v {tool}")]).checked_output();
        PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
    };
    let bin = t.path("bin");
    std::fs::create_dir(&bin).unwrap();
    bald_as(&bin, "ld.lld");
    for tool in ["as", "make"] {
        std::os::unix::fs::symlink(located(tool), bin.join(tool)).unwrap();
    }
    let gcc = located("gcc");
    let a = t.write("a.c", "int f(int);\nint main(void) { return f(41) - 42; }\n");
    let b = t.write("b.c", "int f(int x) { return x + 1; }\n");
    let objects = [t.path("a.o"), t.path("b.o")];
    for (source, object) in [&a, &b].into_iter().zip(&objects) {
        Command::new(&gcc)
            .args(["-O2", "-flto", "-fno-fat-lto-objects", "-c"])
            .arg(source)
            .output_file(object)
            .checked_output();
    }
    let exe = t.path("t.out");
    output_ok(
        Command::new(&gcc)
            .env("PATH", &bin)
            .args(["-O2", "-flto", "-fuse-ld=lld", "-B"])
            .arg(&bin)
            .args(&objects)
            .output_file(&exe),
        "gcc -flto -fuse-ld=lld",
    );
    assert!(run(&exe).status.success());
}

#[test]
fn ld_lld_runs_the_lto_wrapper_the_driver_chose() {
    // `gcc -B dir` runs dir/lto-wrapper (collect2 exports it as
    // COLLECT_LTO_WRAPPER), not the one beside the driver's plugin.
    let Some(t) = gcc_lto_host().then(TestDir::new) else { return };
    let real = Command::new("gcc").arg("-print-prog-name=lto-wrapper").checked_output();
    let real = String::from_utf8(real.stdout).unwrap().trim().to_owned();
    let bin = t.path("bin");
    std::fs::create_dir(&bin).unwrap();
    bald_as(&bin, "ld.lld");
    let marker = t.path("wrapper-ran");
    let wrapper = bin.join("lto-wrapper");
    std::fs::write(&wrapper, format!("#!/bin/sh\n: > '{}'\nexec '{real}' \"$@\"\n", marker.display())).unwrap();
    std::fs::set_permissions(&wrapper, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let a = t.write("a.c", "int f(int);\nint main(void) { return f(41) - 42; }\n");
    let b = t.write("b.c", "int f(int x) { return x + 1; }\n");
    let exe = t.path("t.out");
    output_ok(
        Command::new("gcc")
            .args(["-O2", "-flto", "-fno-fat-lto-objects", "-fuse-ld=lld", "-B"])
            .arg(&bin)
            .args([&a, &b])
            .output_file(&exe),
        "gcc -flto -fuse-ld=lld -B",
    );
    assert!(marker.is_file(), "the driver's lto-wrapper did not run");
    assert!(run(&exe).status.success());
}
