//! Native glibc tests for program startup, loader metadata and static links.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::with_bald;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    output_ok(
        with_bald("cc", t).args(inputs).args(flags).arg("-o").arg(&image),
        &format!("link native fixture {name}"),
    );
    image
}

fn app(t: &mut TestDir, source: &str, dsos: &[&Path], flags: &[&str]) -> PathBuf {
    let main = t.obj("main.c", source, &["-fPIC", "-funwind-tables"]);
    let inputs = std::iter::once(main.as_path()).chain(dsos.iter().copied()).collect::<Vec<_>>();
    link(t, "run", &inputs, flags)
}

fn run(image: &Path) -> String {
    let out = output_ok(Command::new(image).env_remove("LD_LIBRARY_PATH"), "run native glibc fixture");
    String::from_utf8(out.stdout).unwrap()
}

fn shared(t: &mut TestDir, name: &str, source: &str) -> PathBuf {
    let object = t.obj(&format!("{name}.c"), source, &["-fPIC", "-funwind-tables"]);
    link(t, name, &[&object], &["-shared", &format!("-Wl,-soname,{name}")])
}

#[test]
fn tst_debug1() {
    let mut t = TestDir::new();
    let library = shared(&mut t, "full.so", "int example(void) {return 1;}");
    output_ok(
        Command::new("objcopy").arg("--only-keep-debug").arg(library).arg(t.path("debug.so")),
        "extract separate debug object",
    );
    let exe = app(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    if (dlopen("$ORIGIN/debug.so", RTLD_LAZY)) return 1;
    if (!dlerror()) return 2;
    void *good = dlopen("$ORIGIN/full.so", RTLD_NOW);
    if (!good) return 3;
    int (*example)(void) = dlsym(good, "example");
    if (!example || example() != 1) return 4;
    puts("debug rejected");
    return dlclose(good);
}
"#,
        &[],
        &["-ldl"],
    );
    assert_eq!(run(&exe), "debug rejected\n");
}

#[test]
fn tst_null_argv() {
    let mut t = TestDir::new();
    let dso = shared(&mut t, "function.so", "int answer(void) {return 42;}");
    let exe = app(
        &mut t,
        r#"
#include <stddef.h>
int answer(void);
int main(int argc, char **argv) {
    if (argc != 1) return 1;
    argv[0] = argv[1];
    return argv[0] != NULL || answer() != 42;
}
"#,
        &[&dso],
        &["-Wl,-z,lazy,-rpath,$ORIGIN"],
    );
    let output = output_ok(
        Command::new(exe).env("LD_DEBUG", "symbols").env_remove("LD_DEBUG_OUTPUT").env_remove("LD_BIND_NOW"),
        "trace symbol lookup after clearing argv[0]",
    );
    let trace = String::from_utf8(output.stderr).unwrap();
    assert!(trace.contains("symbol=answer;") && trace.contains("function.so"), "{trace}");
}

#[test]
fn tst_linkall_static() {
    if !glibc_static_available() {
        eprintln!("skipping static linkall: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let exe = app(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <math.h>
#include <pthread.h>
#include <resolv.h>
#include <dlfcn.h>
#include <utmp.h>
#include <aio.h>
#include <netdb.h>
void *functions[] = {pow, pthread_create, res_send, dlopen, login, aio_init, getaddrinfo_a};
int main(void) {
    for (unsigned i = 0; i < sizeof functions / sizeof *functions; ++i)
        if (!functions[i]) return 1;
    return 0;
}
"#,
        &[],
        &["-static", "-no-pie", "-lm", "-pthread", "-lresolv", "-ldl", "-lutil", "-lrt", "-lanl"],
    );
    assert!(!readelf_stdout(&["-Wl"], &exe).contains("INTERP"));
    assert!(run(&exe).is_empty());
}

#[test]
fn tst_dl_printf_static() {
    if !glibc_static_available() {
        eprintln!("skipping loader format check: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let mut source = String::from("#include <limits.h>\nvoid _dl_dprintf(int, const char *, ...);\nint main(void) {\n");
    let mut expected = String::new();
    let signed = [0, 1, i32::MAX, -1, i32::MIN + 1, i32::MIN];
    for (expression, value) in ["0", "1", "INT_MAX", "-1", "INT_MIN+1", "INT_MIN"].into_iter().zip(signed) {
        writeln!(source, "_dl_dprintf(1, \"%d\\n\", {expression});").unwrap();
        writeln!(expected, "{value}").unwrap();
    }
    let signed_long = [0, 1, i64::MAX, -1, i64::MIN + 1, i64::MIN];
    for (expression, value) in ["0L", "1L", "LONG_MAX", "-1L", "LONG_MIN+1", "LONG_MIN"].into_iter().zip(signed_long) {
        writeln!(source, "_dl_dprintf(1, \"%ld\\n\", {expression});").unwrap();
        writeln!(expected, "{value}").unwrap();
    }
    for (modifier, expressions, max) in
        [("", ["0U", "1U", "UINT_MAX"], u32::MAX as u64), ("l", ["0UL", "1UL", "ULONG_MAX"], u64::MAX)]
    {
        for (expression, value) in expressions.into_iter().zip([0, 1, max]) {
            writeln!(source, "_dl_dprintf(1, \"%{modifier}u:%{modifier}x\\n\", {expression}, {expression});").unwrap();
            writeln!(expected, "{value}:{value:x}").unwrap();
        }
    }
    source.push_str("return 0; }");
    let exe = app(&mut t, &source, &[], &["-static", "-no-pie"]);
    assert_eq!(run(&exe), expected);
}

const UNWIND: &str = r#"
#include <unwind.h>
#include <unistd.h>
#include <stdint.h>
static _Unwind_Reason_Code visit(struct _Unwind_Context *context, void *data) {
    if (_Unwind_GetIP(context)) ++*(int *)data;
    return _URC_NO_REASON;
}
static int frames(void) {
    int count = 0;
    alarm(15);
    _Unwind_Backtrace(visit, &count);
    alarm(0);
    return count;
}
"#;

#[test]
fn tst_unwind_main() {
    let mut t = TestDir::new();
    let exe = app(
        &mut t,
        &format!("{UNWIND}\n#include <stdio.h>\nint main(void) {{printf(\"%d\\n\", frames());}}"),
        &[],
        &[],
    );
    assert!(run(&exe).trim().parse::<u32>().unwrap() >= 3);
}

#[test]
fn tst_unwind_ctor() {
    let mut t = TestDir::new();
    let library = shared(
        &mut t,
        "ctor.so",
        &format!(
            "{UNWIND}\nstatic int count;\nstatic __attribute__((constructor)) void init(void) {{count = frames();}}\n\
             int result(void) {{return count;}}"
        ),
    );
    let exe = app(
        &mut t,
        "#include <stdio.h>\nint result(void); int main(void) {printf(\"%d\\n\", result());}",
        &[&library],
        &["-Wl,-rpath,$ORIGIN"],
    );
    assert!(run(&exe).trim().parse::<u32>().unwrap() >= 3);
}

#[test]
fn tst_ro_dynamic() {
    let mut t = TestDir::new();
    let object = t.obj("readonly.c", "int value = -1;", &["-fPIC"]);
    let script = t.path("layout.ld");
    std::fs::write(
        &script,
        r#"
PHDRS {
    load PT_LOAD FLAGS(4) FILEHDR PHDRS;
    dynamic PT_DYNAMIC FLAGS(4);
}
SECTIONS {
    . = SIZEOF_HEADERS;
    .dynamic : { *(.dynamic) } :load :dynamic
    .rodata : { *(.data*) } :load
}
"#,
    )
    .unwrap();
    let library = link(
        &t,
        "readonly.so",
        &[&object],
        &["-shared", "-nostdlib", "-Wl,-soname,readonly.so", &format!("-Wl,-T,{}", script.display())],
    );
    let phdr = readelf_stdout(&["-Wl"], &library);
    let dynamic = phdr.lines().find(|line| line.trim_start().starts_with("DYNAMIC")).unwrap();
    assert!(dynamic.split_whitespace().any(|field| field == "R") && !dynamic.contains("RW"), "{phdr}");
    let exe = app(
        &mut t,
        "#include <stdio.h>\nextern int value; int main(void) {printf(\"%d\\n\", value);}",
        &[&library],
        &["-Wl,-rpath,$ORIGIN"],
    );
    assert_eq!(run(&exe), "-1\n");
}

fn protected_data(first: i32) {
    let mut t = TestDir::new();
    let mut libraries = Vec::new();
    for value in [1, 2] {
        libraries.push(shared(
            &mut t,
            &format!("protected{value}.so"),
            &format!(
                "__attribute__((visibility(\"protected\"))) int data = {value};\n\
                 int *from{value}(void) {{return &data;}}"
            ),
        ));
    }
    let primary = (first - 1) as usize;
    let dso = [&*libraries[primary], &*libraries[1 - primary]];
    let exe = app(
        &mut t,
        r#"
#include <stdio.h>
extern int data;
int *from1(void), *from2(void);
int main(void) {
    int *first = from1(), *second = from2();
    if (*first != 1 || *second != 2 || first == second) return 1;
    if (&data != (data == 1 ? first : second)) return 2;
    printf("%d\n", data);
    return 0;
}
"#,
        &dso,
        &["-pie", "-Wl,-rpath,$ORIGIN"],
    );
    assert!(!readelf_stdout(&["-Wr"], &exe).contains("R_X86_64_COPY"));
    assert_eq!(run(&exe), format!("{first}\n"));
}

#[test]
fn tst_protected1a() {
    protected_data(1);
}

#[test]
fn tst_protected1b() {
    protected_data(2);
}

fn rseq_ranges(alignment: usize, static_link: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping static rseq ranges: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let object =
        t.obj("rseq-module.c", "__thread int module_tls __attribute__((tls_model(\"initial-exec\")));", &["-fPIC"]);
    let library = link(&t, "rseq-module.so", &[&object], &["-shared", "-nostdlib", "-Wl,-soname,rseq-module.so"]);
    let main = format!(
        "#define MAIN_ALIGNMENT {alignment}\n{}",
        r#"
#define _GNU_SOURCE
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <sys/rseq.h>
#include <unistd.h>
#ifndef AT_RSEQ_ALIGN
#define AT_RSEQ_ALIGN 28
#endif
static volatile __thread int main_tls __attribute__((aligned(MAIN_ALIGNMENT)));

static void range(const char *name, const void *start, size_t length) {
    printf("%s %lu %zu\n", name, (unsigned long)(uintptr_t)start, length);
}
static int tls_range(struct dl_phdr_info *info, size_t bytes, void *context) {
    if (!info->dlpi_tls_data) return 0;
    for (size_t i = 0; i < info->dlpi_phnum; ++i) {
        if (info->dlpi_phdr[i].p_type == PT_TLS) {
            range("tls", info->dlpi_tls_data, info->dlpi_phdr[i].p_memsz);
            if (context && info->dlpi_tls_data == *(void **)context) *(void **)context = NULL;
        }
    }
    return 0;
}
static void snapshot(void *allocation, void *heap, void *module) {
    printf("snapshot\n");
    size_t alignment = getauxval(AT_RSEQ_ALIGN);
    if (alignment < 32) alignment = 32;
    size_t size = __rseq_size ? (__rseq_size + alignment - 1) / alignment * alignment : 32;
    range("rseq", (char *)__builtin_thread_pointer() + __rseq_offset, size);
    range("malloc", allocation, 16);
    range("brk", heap, 1);
    dl_iterate_phdr(tls_range, &module);
    if (module) range("dynamic", module, sizeof(int));
}
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *heap = sbrk(0), *allocation = malloc(16);
    if (!allocation) return 2;
    main_tls = 2;
    if ((uintptr_t)&main_tls % MAIN_ALIGNMENT) return 3;
    snapshot(allocation, heap, NULL);
    fflush(stdout);
    void *handle = dlopen(argv[1], RTLD_NOW);
    if (!handle) {fputs(dlerror(), stderr); return 4;}
    int *slot = dlsym(handle, "module_tls");
    if (!slot) return 5;
    snapshot(allocation, heap, slot);
    free(allocation);
    return dlclose(handle);
}
"#
    );
    let flags = if static_link { &["-static", "-no-pie", "-ldl"][..] } else { &["-pie", "-ldl"][..] };
    let exe = app(&mut t, &main, &[], flags);
    let output = output_ok(Command::new(exe).arg(library), "collect rseq and TLS address ranges");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let snapshots: Vec<_> = stdout.split("snapshot\n").filter(|part| !part.is_empty()).collect();
    assert_eq!(snapshots.len(), 2, "{stdout}");
    for snapshot in snapshots {
        let mut ranges = snapshot
            .lines()
            .map(|line| {
                let mut fields = line.split_whitespace();
                let label = fields.next().unwrap();
                let start: u64 = fields.next().unwrap().parse().unwrap();
                let length: u64 = fields.next().unwrap().parse().unwrap();
                assert!(start > 0 && length > 0, "{line}");
                (start, start.checked_add(length).unwrap(), label)
            })
            .collect::<Vec<_>>();
        assert!(ranges.len() >= 4 && ranges.iter().any(|range| range.2 == "tls"), "{stdout}");
        ranges.sort_unstable();
        assert!(ranges.windows(2).all(|pair| pair[0].1 <= pair[1].0), "overlapping ranges: {ranges:?}");
    }
}

#[test]
fn tst_rseq_tls_range() {
    rseq_ranges(4, false);
}

#[test]
fn tst_rseq_tls_range_4096() {
    rseq_ranges(4096, false);
}

#[test]
fn tst_rseq_tls_range_static() {
    rseq_ranges(4, true);
}

#[test]
fn tst_rseq_tls_range_4096_static() {
    rseq_ranges(4096, true);
}
