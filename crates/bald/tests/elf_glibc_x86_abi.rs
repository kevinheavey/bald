//! glibc x86-64 relocations and vector argument preservation across the PLT.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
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
    Command::new(exe).checked_as("call through relocated .quad");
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

fn vector_arguments(bytes: usize, cc_flag: &str, auditors: usize, rewrite: bool) {
    let mut t = TestDir::new();
    let preamble = format!("typedef int Vec __attribute__((vector_size({bytes})));\n");
    let arguments: Vec<_> = (0..8).map(|i| format!("Vec v{i}")).collect();
    let arguments = arguments.join(", ");
    let lanes = bytes / 4;
    let adjustment = usize::from(rewrite) * auditors;
    let implementation = format!(
        r#"{preamble}
#include <stdlib.h>
Vec lanes({arguments}) {{
    const Vec args[] = {{v0, v1, v2, v3, v4, v5, v6, v7}};
    Vec result;
    for (int n = 0; n < {lanes}; ++n) {{
        for (int i = 0; i < 8; ++i)
            if (args[i][n] != (i + 1) * 100 + n + {adjustment}) abort();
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
        if (result[n] != 0x12349876 + n + {adjustment}) return 1;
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
    let modules = (0..auditors).map(|index| vector_auditor(&mut t, bytes, cc_flag, rewrite, index)).collect::<Vec<_>>();
    let mut command = Command::new(exe);
    command.env_remove("LD_BIND_NOW").env_remove("LD_AUDIT").env_remove("LD_PRELOAD");
    if !modules.is_empty() {
        command.env("LD_AUDIT", std::env::join_paths(modules).unwrap());
    }
    let output = output_ok(&mut command, "run lazy vector PLT call");
    let trace = String::from_utf8(output.stderr).unwrap();
    for index in 0..auditors {
        assert_eq!(trace.matches(&format!("enter {index}\n")).count(), 1, "{trace}");
        assert_eq!(trace.matches(&format!("exit {index}\n")).count(), 1, "{trace}");
    }
}

#[test]
fn tst_sse() {
    vector_arguments(16, "-msse2", 0, false);
}

#[test]
fn tst_avx() {
    if std::is_x86_feature_detected!("avx") {
        vector_arguments(32, "-mavx", 0, false);
    } else {
        eprintln!("skipping AVX vector call: AVX unavailable");
    }
}

#[test]
fn tst_avx512() {
    if std::is_x86_feature_detected!("avx512f") {
        vector_arguments(64, "-mavx512f", 0, false);
    } else {
        eprintln!("skipping AVX-512 vector call: AVX-512F unavailable");
    }
}

fn vector_auditor(t: &mut TestDir, bytes: usize, cc_flag: &str, rewrite: bool, index: usize) -> PathBuf {
    let source = format!(
        "#define WIDTH {bytes}\n#define REWRITE {}\n#define INDEX {index}\n{}",
        u8::from(rewrite),
        r#"
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

unsigned int la_version(unsigned int version) {return version;}
unsigned int la_objopen(struct link_map *map, Lmid_t id, uintptr_t *cookie) {
    return LA_FLG_BINDFROM | LA_FLG_BINDTO;
}
static void clobber(void) {
#if WIDTH == 64
    asm volatile ("vpxord %%zmm0,%%zmm0,%%zmm0\n\tvpxord %%zmm1,%%zmm1,%%zmm1" ::: "zmm0", "zmm1");
#elif WIDTH == 32
    asm volatile ("vxorps %%ymm0,%%ymm0,%%ymm0\n\tvxorps %%ymm1,%%ymm1,%%ymm1" ::: "ymm0", "ymm1");
#else
    asm volatile ("pxor %%xmm0,%%xmm0\n\tpxor %%xmm1,%%xmm1" ::: "xmm0", "xmm1");
#endif
}
Elf64_Addr la_x86_64_gnu_pltenter(Elf64_Sym *symbol, unsigned int n, uintptr_t *from,
    uintptr_t *to, La_x86_64_regs *regs, unsigned int *flags, const char *name, long *frame) {
    if (strcmp(name, "lanes")) return symbol->st_value;
    for (int i = 0; i < 8; ++i) {
        int values[WIDTH / sizeof(int)];
#if WIDTH == 16
        memcpy(values, &regs->lr_xmm[i], WIDTH);
#else
        memcpy(values, &regs->lr_vector[i], WIDTH);
#endif
        for (int lane = 0; lane < sizeof values / sizeof *values; ++lane) {
            if (values[lane] != (i + 1) * 100 + lane + REWRITE * INDEX) abort();
            values[lane] += REWRITE;
        }
        if (REWRITE) {
#if WIDTH > 16
            memcpy(&regs->lr_vector[i], values, WIDTH);
#else
            memcpy(&regs->lr_xmm[i], values, 16);
#endif
        }
    }
    dprintf(2, "enter %d\n", INDEX);
    *frame = 0;
    clobber();
    return symbol->st_value;
}
unsigned int la_x86_64_gnu_pltexit(Elf64_Sym *symbol, unsigned int n, uintptr_t *from,
    uintptr_t *to, const La_x86_64_regs *input, La_x86_64_retval *out, const char *name) {
    if (strcmp(name, "lanes")) return 0;
    int values[WIDTH / sizeof(int)];
#if WIDTH == 16
    memcpy(values, &out->lrv_xmm0, WIDTH);
#else
    memcpy(values, &out->lrv_vector0, WIDTH);
#endif
    for (int lane = 0; lane < sizeof values / sizeof *values; ++lane) {
        if (values[lane] < 0x12349876 + lane || values[lane] > 0x12349876 + lane + 2) abort();
        values[lane] += REWRITE;
    }
    if (REWRITE) {
#if WIDTH > 16
        memcpy(&out->lrv_vector0, values, WIDTH);
#else
        memcpy(&out->lrv_xmm0, values, 16);
#endif
    }
    dprintf(2, "exit %d\n", INDEX);
    clobber();
    return 0;
}
"#
    );
    let object = t.obj(&format!("audit{index}.c"), &source, &["-O2", "-fPIC", cc_flag]);
    link(t, &format!("audit{index}.so"), &[&object], &["-shared"])
}

#[test]
fn tst_audit3() {
    vector_arguments(16, "-msse2", 1, false);
}

#[test]
fn tst_audit4() {
    if std::is_x86_feature_detected!("avx") {
        vector_arguments(32, "-mavx", 1, false);
    }
}

#[test]
fn tst_audit5() {
    vector_arguments(16, "-msse2", 1, true);
}

#[test]
fn tst_audit6() {
    if std::is_x86_feature_detected!("avx") {
        vector_arguments(32, "-mavx", 2, true);
    }
}

#[test]
fn tst_audit7() {
    if std::is_x86_feature_detected!("avx") {
        vector_arguments(32, "-mavx", 1, true);
    }
}

#[test]
fn tst_audit10() {
    if std::is_x86_feature_detected!("avx512f") {
        vector_arguments(64, "-mavx512f", 1, false);
    }
}

#[test]
fn tst_split_dynreloc() {
    let mut t = TestDir::new();
    let main = t.obj(
        "main.c",
        r#"
#include <stdio.h>
static int value = 42;
static int *volatile extra __attribute__((section(".bar"))) = &value;
int main(void) {printf("foo %d\n", *extra);return 0;}
"#,
        &["-fPIE"],
    );
    let script = write_fixture(t.path("layout.ld"), "SECTIONS { .bar : { *(.bar) } } INSERT AFTER .rela.dyn;\n");
    let exe = link(&t, "split", &[&main], &["-pie", &format!("-Wl,-T,{}", script.display())]);
    let sections = readelf_stdout(&["-WS"], &exe);
    let start = sections.find(" .rela.dyn ").unwrap();
    assert!(sections[start..].contains(" .bar "), "{sections}");
    let output = Command::new(exe).env("LD_BIND_NOW", "1").checked_as("run ELF with inserted relocated section");
    assert_eq!(output.stdout, b"foo 42\n");
}

fn plt_rewrite(mode: u8) {
    let mut t = TestDir::new();
    let help = Command::new("ld").arg("--help").checked_as("find mark-plt support");
    bald_test_support_host_tools::skip_unless!(
        String::from_utf8(help.stdout).unwrap().contains("-z mark-plt"),
        "skipping PLT rewrite check: system linker cannot generate DT_X86_64_PLT"
    );
    let module_source = match mode {
        1 => "int inner(void) {return 42;} int invoke(void) {return inner();}",
        _ => "int distant(void); int (*saved)(void); int invoke(void) {return distant() + saved();}",
    };
    let object = t.obj("marked.c", module_source, &["-fPIC", "-fsemantic-interposition"]);
    let library = t.path("marked.so");
    // The marked DSO is the GNU runtime-loader fixture. Bald links the caller.
    Command::new("cc")
        .arg(object)
        .args(["-shared", "-Wl,-z,mark-plt,-z,now,-soname,marked.so", "-o"])
        .arg(&library)
        .checked_as("link GNU PLT fixture");
    let tags = readelf_stdout(&["-Wd"], &library);
    assert!(tags.contains("X86_64_PLT"), "{tags}");
    let source = if mode == 1 {
        "int invoke(void); int main(void) {return invoke() != 42;}"
    } else {
        "int invoke(void); extern int (*saved)(void); int distant(void) {return 21;} int main(void) {saved=distant;return invoke()!=42;}"
    };
    let main = t.obj("caller.c", source, &["-fPIC"]);
    let executable = link(&t, "rewrite", &[&main, &library], &["-no-pie", "-Wl,-z,now,-rpath,$ORIGIN", "-rdynamic"]);
    let out = Command::new(executable)
        .env_clear()
        .env("GLIBC_TUNABLES", format!("glibc.cpu.plt_rewrite={mode}"))
        .env("LD_DEBUG", "files:bindings")
        .checked_as("run loader PLT rewrite mode");
    let log = String::from_utf8(out.stderr).unwrap();
    assert!(log.contains("marked.so") && log.contains(if mode == 1 { "inner" } else { "distant" }), "{log}");
    if mode == 1 && log.contains("changing '") {
        assert!(log.contains("changing 'inner' PLT entry") && log.contains("direct branch"), "{log}");
    }
}

#[test]
fn tst_plt_rewrite1() {
    plt_rewrite(1);
}

#[test]
fn tst_plt_rewrite2() {
    plt_rewrite(2);
}
