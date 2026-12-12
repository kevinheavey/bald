//! ELF process startup, segment alignment and loader checks from glibc.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_elf_types::PT_LOAD;
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn link(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    let mut command = with_bald("cc", t);
    command.current_dir(t.dir.path()).args(inputs).args(flags);
    if !flags.contains(&"-static-pie") {
        command.arg("-Wl,-rpath,$ORIGIN");
    }
    output_ok(command.arg("-o").arg(&image), &format!("link {name}"));
    image
}

fn run(exe: &Path) -> Output {
    output_ok(Command::new(exe).env_remove("LD_LIBRARY_PATH"), &format!("run {}", exe.display()))
}

fn interpreter(exe: &Path) -> PathBuf {
    let headers = readelf_stdout(&["-Wl"], exe);
    headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'))
        .map(PathBuf::from)
        .unwrap_or_else(|| panic!("missing PT_INTERP from {}", exe.display()))
}

#[test]
fn argv0test() {
    let mut t = TestDir::new();
    let main = t.obj(
        "argv.c",
        "#include <stdio.h>\nint main(int argc, char **argv) { return argc < 1 || puts(argv[0]) < 0; }",
        &["-fPIE"],
    );
    let exe = link(&t, "argv0test", &[&main], &["-pie"]);
    let out = Command::new(interpreter(&exe))
        .env_remove("LD_LIBRARY_PATH")
        .arg("--library-path")
        .arg(t.dir.path())
        .args(["--argv0", "test-argv0"])
        .arg(&exe)
        .checked_as("invoke the interpreter with an overridden argv[0]");
    assert_eq!(out.stdout, b"test-argv0\n");
}

#[test]
fn tst_auxv() {
    let mut t = TestDir::new();
    let object = t.obj(
        "auxv.c",
        r#"
#include <errno.h>
#include <stdio.h>
#include <sys/auxv.h>
int main(void) {
    errno = 0;
    unsigned long missing = getauxval(~0UL);
    printf("%lu %d\n", missing, errno);
    errno = 0;
    const char *path = (const char *)getauxval(AT_EXECFN);
    printf("%d\n", errno);
    if (path) puts(path);
    return 0;
}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "auxv", &[&object], &["-pie"]);
    let expected = format!("0 {}\n0\n{}\n", libc::ENOENT, exe.display());
    assert_eq!(run(&exe).stdout, expected.as_bytes());
}

fn pie_interposition(t: &mut TestDir) -> PathBuf {
    let lib = t.obj(
        "dep.c",
        "int foo(void) { return 21; } int from_dso(void) { return foo(); }",
        &["-fPIC", "-fsemantic-interposition"],
    );
    let dso = link(t, "libpie.so", &[&lib], &["-shared", "-Wl,-soname,libpie.so"]);
    let main = t.obj(
        "main.c",
        "#include <stdio.h>\nint foo(void) { return 34; } int from_dso(void);\nint main(void) { printf(\"%d\\n\", from_dso()); }",
        &["-fPIE"],
    );
    link(t, "tst-pie1", &[&main, &dso], &["-pie"])
}

#[test]
fn tst_pie1() {
    let mut t = TestDir::new();
    assert_eq!(run(&pie_interposition(&mut t)).stdout, b"34\n");
}

#[test]
fn tst_dlopen_pie() {
    let mut t = TestDir::new();
    let target = pie_interposition(&mut t);
    let object = t.obj(
        "dlopen.c",
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    int modes[] = {RTLD_LAZY, RTLD_NOW};
    for (int i = 0; i < 2; ++i) {
        void *handle = dlopen(argv[1], modes[i]);
        if (handle) { dlclose(handle); return 1; }
        const char *message = dlerror();
        if (!message) return 2;
        puts(message);
    }
    return 0;
}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "open-pie", &[&object], &["-pie", "-ldl"]);
    let out = Command::new(exe).arg(&target).checked_as("reject dlopen of a separate PIE");
    let expected = format!("{}: cannot dynamically load position-independent executable\n", target.display());
    assert_eq!(out.stdout, expected.repeat(2).as_bytes());
}

#[test]
fn tst_pie2() {
    let mut t = TestDir::new();
    let object = t.obj(
        "ctor.c",
        r#"
#include <stdio.h>
static int counter;
static __attribute__((constructor)) void initialize(void) { printf("%d\n", counter++); }
int main(void) { printf("%d\n", counter); return 0; }
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "ctor", &[&object], &["-pie"]);
    assert_eq!(run(&exe).stdout, b"0\n1\n");
}

fn pie_layout(static_pie: bool, bss: bool) {
    if static_pie && !glibc_static_available() {
        eprintln!("skipping static PIE: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let source = if bss {
        r#"
#include <stdint.h>
#include <stdio.h>
static _Alignas(65536) volatile unsigned char bss[0xb5dce8];
int main(void) {
    printf("%lu %u %u\n", (unsigned long)((uintptr_t)&bss[0] % 65536), bss[0], bss[sizeof bss - 1]);
    bss[0] = 4;
    bss[sizeof bss - 1] = 7;
    printf("%u %u\n", bss[0], bss[sizeof bss - 1]);
}
"#
    } else {
        "#include <stdio.h>\nint main(void) { puts(\"Hello\"); }"
    };
    let object = t.obj("pie.c", source, &["-fPIE"]);
    let mut flags = vec![if static_pie { "-static-pie" } else { "-pie" }];
    if !bss {
        flags.push("-Wl,-Ttext-segment=0x400000");
    }
    let exe = link(&t, "layout", &[&object], &flags);
    let program_headers = readelf_stdout(&["-Wl"], &exe);
    assert_eq!(program_headers.contains("INTERP"), !static_pie, "{program_headers}");
    if !bss {
        let first_load = program_headers.split_whitespace().skip_while(|&word| word != "LOAD").nth(2).unwrap();
        assert_eq!(u64::from_str_radix(first_load.trim_start_matches("0x"), 16).unwrap(), 0x400000);
    }
    let out = run(&exe);
    assert_eq!(out.stdout, if bss { b"0 0 0\n4 7\n".as_slice() } else { b"Hello\n".as_slice() });
}

#[test]
fn tst_pie_address() {
    pie_layout(false, false);
}

#[test]
fn tst_pie_address_static() {
    // glibc 2.41 behaviour: a GNU ld 2.44 link fails it alike on glibc 2.39.
    bald_test_support_host_tools::skip_unless!(bald_test_support_dynamic::loader_probe::glibc_at_least(2, 41));
    pie_layout(true, false);
}

#[test]
fn tst_pie_bss() {
    pie_layout(false, true);
}

#[test]
fn tst_pie_bss_static() {
    pie_layout(true, true);
}

fn absolute(value: usize) {
    let mut t = TestDir::new();
    let lib = t.obj("absolute.c", "extern char absolute; void *get_absolute(void) { return &absolute; }", &["-fPIC"]);
    std::fs::write(t.path("absolute.lds"), format!("absolute = 0x{value:x};\n")).unwrap();
    let dso = link(&t, "absolute.so", &[&lib], &["-shared", "-Wl,-soname,absolute.so,absolute.lds"]);
    let symbols = readelf_stdout(&["-Ws"], &dso);
    assert!(symbols.lines().any(|line| line.contains(" ABS ") && line.ends_with(" absolute")), "{symbols}");
    let main = t.obj(
        "main.c",
        "#include <stdint.h>\n#include <stdio.h>\nvoid *get_absolute(void);\nint main(void) { printf(\"%lx\\n\", (unsigned long)(uintptr_t)get_absolute()); }",
        &["-fPIE"],
    );
    let exe = link(&t, "check-absolute", &[&main, &dso], &["-pie"]);
    assert_eq!(run(&exe).stdout, format!("{value:x}\n").as_bytes());
}

#[test]
fn tst_absolute_sym() {
    absolute(0x55aa);
}

#[test]
fn tst_absolute_zero() {
    absolute(0);
}

fn lower_first_load_alignment(image: &Path, alignment: u64) {
    let mut bytes = std::fs::read(image).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    let table_offset = u64::from_le_bytes(bytes[32..40].try_into().unwrap()) as usize;
    let entry_size = u16::from_le_bytes(bytes[54..56].try_into().unwrap()) as usize;
    let count = u16::from_le_bytes(bytes[56..58].try_into().unwrap()) as usize;
    let table = &mut bytes[table_offset..table_offset + entry_size * count];
    let load = table
        .chunks_exact_mut(entry_size)
        .find(|header| u32::from_le_bytes(header[..4].try_into().unwrap()) == PT_LOAD)
        .expect("DSO should have a PT_LOAD segment");
    assert_eq!(u64::from_le_bytes(load[48..56].try_into().unwrap()), 0x200000);
    load[48..56].copy_from_slice(&alignment.to_le_bytes());
    std::fs::write(image, bytes).unwrap();
}

fn segment_alignment(first_load: Option<u64>, align_main: bool) {
    let mut t = TestDir::new();
    let source = r#"
#include <stdint.h>
_Alignas(0x200000) int aligned_dso = 1;
uintptr_t alignment(void) { return (uintptr_t)&aligned_dso % 0x200000; }
"#;
    let dep = t.obj("dep.c", source, &["-fPIC"]);
    let dso = link(&t, "aligned.so", &[&dep], &["-shared", "-Wl,-soname,aligned.so,-z,max-page-size=0x200000"]);
    if let Some(alignment) = first_load {
        lower_first_load_alignment(&dso, alignment);
    }
    let source = r#"
#include <stdint.h>
#include <stdio.h>
uintptr_t alignment(void);
#ifdef ALIGN_MAIN
_Alignas(0x200000) int aligned_main = 1;
#endif
int main(void) {
    printf("%lu\n", (unsigned long)alignment());
#ifdef ALIGN_MAIN
    printf("%lu\n", (unsigned long)((uintptr_t)&aligned_main % 0x200000));
#endif
    return 0;
}
"#;
    let flags = if align_main { &["-fPIE", "-DALIGN_MAIN"][..] } else { &["-fPIE"][..] };
    let main = t.obj("alignment.c", source, flags);
    let exe = link(&t, "check-alignment", &[&main, &dso], &["-pie", "-Wl,-z,max-page-size=0x200000"]);
    assert_eq!(run(&exe).stdout, if align_main { b"0\n0\n".as_slice() } else { b"0\n".as_slice() });
}

#[test]
fn tst_p_align1() {
    segment_alignment(Some(0x100000), false);
}

#[test]
fn tst_p_align2() {
    segment_alignment(Some(1), false);
}

#[test]
fn tst_align3() {
    segment_alignment(None, true);
}

#[test]
fn tst_p_align3() {
    let mut t = TestDir::new();
    let dl = t.obj("dep.c", "int do_load_test(void) {return 0;}", &["-fPIC"]);
    let dso = link(
        &t,
        "small-page.so",
        &[&dl],
        &["-shared", "-Wl,-soname,small-page.so,-z,max-page-size=0x100,-z,common-page-size=0x100"],
    );
    let main = t.obj("main.c", "int do_load_test(void); int main(void) { return do_load_test(); }", &["-fPIE"]);
    let exe = link(&t, "small-page", &[&main, &dso], &["-pie"]);
    let out = Command::new(exe).env_remove("LD_LIBRARY_PATH").output().unwrap();
    let error = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(127), "{error}");
    assert!(error.contains("ELF load command address/offset not page-aligned"), "{error}");
}

const STACK_ASM: &str = r#"
.macro report name, marker, section
    .text
    .globl \name
    .type \name,@function
\name:
    movq %rsp, %rdx
    andl $15, %edx
    leaq .Lformat(%rip), %rdi
    movl $\marker, %esi
    xorl %eax, %eax
    jmp printf@PLT
    .pushsection \section,"aw"
    .quad \name
    .popsection
.endm
.section .rodata
.Lformat:
    .asciz "%c:%d\n"
.section .note.GNU-stack,"",@progbits
"#;

fn stack_callbacks(t: &mut TestDir, dso: bool) -> PathBuf {
    let id = if dso { "dso" } else { "main" };
    let (init, fini) = if dso { (68, 100) } else { (69, 101) };
    // The callback is entered with %rsp == 8 (mod 16) on SysV x86-64.
    // Pass its entry stack alignment and a marker without a compiler prologue.
    let source = format!("{STACK_ASM}\nreport {id}_init,{init},.init_array\nreport {id}_fini,{fini},.fini_array\n");
    t.obj(&format!("stack-{id}.s"), &source, &[])
}

#[test]
fn tst_align() {
    let mut t = TestDir::new();
    let module = stack_callbacks(&mut t, true);
    link(&t, "stack.so", &[&module], &["-shared", "-Wl,-soname,stack.so"]);
    let main = t.obj(
        "main.c",
        r#"
#include <dlfcn.h>
int main(void) {
    void *handle = dlopen("stack.so", RTLD_LAZY);
    return handle ? dlclose(handle) : 1;
}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "align", &[&main], &["-pie", "-ldl"]);
    assert_eq!(run(&exe).stdout, b"D:8\nd:8\n");
}

#[test]
fn tst_align2() {
    let mut t = TestDir::new();
    let dso_callbacks = stack_callbacks(&mut t, true);
    let library = link(&t, "stack.so", &[&dso_callbacks], &["-shared", "-Wl,-soname,stack.so"]);
    let exe_callbacks = stack_callbacks(&mut t, false);
    let main = t.obj(
        "main.c",
        "extern void dso_init(void); extern void main_init(void); int main(void) { dso_init(); main_init(); return 0; }",
        &["-fPIE"],
    );
    let exe = link(&t, "align2", &[&main, &exe_callbacks, &library], &["-pie"]);
    assert_eq!(run(&exe).stdout, b"D:8\nE:8\nD:8\nE:8\ne:8\nd:8\n");
}
