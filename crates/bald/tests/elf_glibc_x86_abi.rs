//! glibc x86-64 relocations and vector argument preservation across the PLT.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let path = t.path(name);
    output_ok(
        with_bald("cc", t).args(inputs).args(flags).arg("-o").arg(&path),
        &format!("link x86 ABI fixture {name}"),
    );
    path
}

fn quad(pie: bool, exported: bool, addend: i64) {
    let mut t = TestDir::new();
    let binding = if exported { ".globl target" } else { ".local target" };
    let module = t.obj(
        "quad.S",
        &format!(
            r#"
.section .data.rel.ro,"aw",@progbits
.p2align 3
pointer:
    .quad target + {addend}
.text
{binding}
.type target,@function
target:
    movl $42, %eax
    ret
.size target, .-target
.globl read_pointer
.type read_pointer,@function
read_pointer:
    movq pointer(%rip), %rax
    subq ${addend}, %rax
    jmp *%rax
.size read_pointer, .-read_pointer
.section .note.GNU-stack,"",@progbits
"#
        ),
        &["-fPIC"],
    );
    let relocations = readelf_stdout(&["-Wr"], &module);
    assert!(relocations.contains("R_X86_64_64") && relocations.contains(&format!("{addend:x}")), "{relocations}");
    let main = t.obj("main.c", "int read_pointer(void); int main(void) {return read_pointer() != 42;}", &["-fPIE"]);
    let (dep, flags): (_, &[_]) = if pie {
        (module, &["-pie"])
    } else {
        (link(&t, "quad.so", &[&module], &["-shared", "-Wl,-soname,quad.so"]), &["-no-pie", "-Wl,-rpath,$ORIGIN"])
    };
    let exe = link(&t, "quad", &[&main, &dep], flags);
    let final_image = if pie { &exe } else { &dep };
    let final_relocs = readelf_stdout(&["-Wr"], final_image);
    let expected = if exported && !pie { "R_X86_64_64" } else { "R_X86_64_RELATIVE" };
    assert!(final_relocs.contains(expected), "{final_relocs}");
    output_ok(&mut Command::new(exe), "call through relocated .quad");
}

#[test]
fn tst_quad1() {
    quad(false, true, 0x7fff_ffff);
}

#[test]
fn tst_quad2() {
    quad(false, false, 0x7fff_0000);
}

#[test]
fn tst_quad1pie() {
    quad(true, true, 0x7fff_0000);
}

#[test]
fn tst_quad2pie() {
    quad(true, false, 0x7fff_0000);
}

fn vector_arguments(bytes: usize, cc_flag: &str) {
    let mut t = TestDir::new();
    let preamble = format!("typedef int Vec __attribute__((vector_size({bytes})));\n");
    let arguments: Vec<_> = (0..8).map(|i| format!("Vec v{i}")).collect();
    let arguments = arguments.join(", ");
    let lanes = bytes / 4;
    let implementation = format!(
        r#"{preamble}
#include <stdlib.h>
Vec lanes({arguments}) {{
    const Vec args[] = {{v0, v1, v2, v3, v4, v5, v6, v7}};
    Vec result;
    for (int n = 0; n < {lanes}; ++n) {{
        for (int i = 0; i < 8; ++i)
            if (args[i][n] != (i + 1) * 100 + n) abort();
        result[n] = 0x12349876 + n;
    }}
    return result;
}}
"#
    );
    let caller = format!(
        r#"{preamble}
Vec lanes({arguments});
int main(void) {{
    Vec args[8];
    for (int i = 0; i < 8; ++i)
        for (int n = 0; n < {lanes}; ++n) args[i][n] = (i + 1) * 100 + n;
    Vec result = lanes(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7]);
    for (int n = 0; n < {lanes}; ++n)
        if (result[n] != 0x12349876 + n) return 1;
    return 0;
}}
"#
    );
    let module = t.obj("lanes.c", &implementation, &["-O2", "-fPIC", cc_flag]);
    let library = link(&t, "lanes.so", &[&module], &["-shared", "-Wl,-soname,lanes.so"]);
    let main = t.obj("main.c", &caller, &["-O2", "-fPIE", "-fplt", cc_flag]);
    let exe = link(&t, "vectors", &[&main, &library], &["-pie", "-Wl,-z,lazy,-rpath,$ORIGIN"]);
    let relocations = readelf_stdout(&["-Wr"], &exe);
    assert!(relocations.lines().any(|line| line.contains("R_X86_64_JUMP_SLOT") && line.contains("lanes")));
    output_ok(
        Command::new(exe).env_remove("LD_BIND_NOW").env_remove("LD_AUDIT").env_remove("LD_PRELOAD"),
        "run lazy vector PLT call",
    );
}

#[test]
fn tst_sse() {
    vector_arguments(16, "-msse2");
}

#[test]
fn tst_avx() {
    if std::is_x86_feature_detected!("avx") {
        vector_arguments(32, "-mavx");
    } else {
        eprintln!("skipping AVX vector call: AVX unavailable");
    }
}

#[test]
fn tst_avx512() {
    if std::is_x86_feature_detected!("avx512f") {
        vector_arguments(64, "-mavx512f");
    } else {
        eprintln!("skipping AVX-512 vector call: AVX-512F unavailable");
    }
}
