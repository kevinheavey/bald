//! Native glibc tests for program startup, loader metadata and static links.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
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
    let out = Command::new(image).env_remove("LD_LIBRARY_PATH").checked_as("run native glibc fixture");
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
    Command::new("objcopy")
        .arg("--only-keep-debug")
        .arg(library)
        .arg(t.path("debug.so"))
        .checked_as("extract separate debug object");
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
    let output = Command::new(exe)
        .env("LD_DEBUG", "symbols")
        .env_remove("LD_DEBUG_OUTPUT")
        .env_remove("LD_BIND_NOW")
        .checked_as("trace symbol lookup after clearing argv[0]");
    let trace = String::from_utf8(output.stderr).unwrap();
    assert!(trace.contains("symbol=answer;") && trace.contains("function.so"), "{trace}");
}

#[test]
fn tst_linkall_static() {
    skip_unless!(glibc_static_available(), "skipping static linkall: static glibc development files unavailable");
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
    skip_unless!(glibc_static_available(), "skipping loader format check: static glibc development files unavailable");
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
    let script = write_fixture(
        t.path("layout.ld"),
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
    );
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
    let output = Command::new(exe).arg(library).checked_as("collect rseq and TLS address ranges");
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

#[test]
fn tst_dst_static() {
    skip_unless!(
        glibc_static_available(),
        "skipping static dynamic string tokens: static glibc development files unavailable"
    );
    let mut t = TestDir::new();
    let exe = app(&mut t, "int main(void) {return 0;}", &[], &["-static", "-no-pie"]);
    Command::new(exe).env("LD_LIBRARY_PATH", "$ORIGIN").checked_as("start static ELF with an ORIGIN search token");
}

#[test]
fn tst_create_format1() {
    skip_unless!(
        glibc_static_available(),
        "skipping static loader exception formatting: static glibc development files unavailable"
    );
    let mut t = TestDir::new();
    let source = r#"
#include <stdio.h>
#include <string.h>
struct dl_exception {
    const char *objname;
    const char *errstring;
    char *message_buffer;
};
void _dl_exception_create_format(struct dl_exception *, const char *, const char *, ...);
void _dl_exception_free(struct dl_exception *);
#define RECORD(format, value) do {     _dl_exception_create_format(&ex, name, format, value);     printf("%s|%s\n", ex.objname, ex.errstring);     _dl_exception_free(&ex); } while (0)
int main(int argc, char **argv) {
    struct dl_exception ex;
    if (argc > 1) {
        _dl_exception_create_format(&ex, NULL, "%p", NULL);
        return 1;
    }
    for (int i = 0; i < 2; ++i) {
        const char *name = i ? "object" : NULL;
        RECORD("%s", "detail");
        RECORD("%s%%-test", "detail");
        RECORD("%x", 123u);
        RECORD("%lx-test", ~2ul);
        RECORD("%zx", ~(size_t)1);
    }
    return 0;
}
"#;
    let exe = app(&mut t, source, &[], &["-static", "-no-pie"]);
    let sample = ["detail", "detail%-test", "0000007b", "fffffffffffffffd-test", "fffffffffffffffe"];
    let mut expected = String::new();
    for name in ["", "object"] {
        for message in sample {
            writeln!(expected, "{name}|{message}").unwrap();
        }
    }
    assert_eq!(run(&exe), expected);
    let out = Command::new(exe).arg("invalid").output().unwrap();
    assert_eq!(out.status.code(), Some(127));
    assert_eq!(out.stderr, b"Fatal error: invalid format in exception string\n");
}

fn no_malloc(mode: Option<&str>) {
    let mut t = TestDir::new();
    let extra = mode.map(|_| {
        shared(
            &mut t,
            "extra.so",
            r#"
#define _GNU_SOURCE
#include <link.h>
#include <unistd.h>
unsigned int la_version(unsigned int version) {
    write(2, "audit ready\n", 12);
    return version;
}
__attribute__((constructor)) static void setup(void) {
    write(2, "module ready\n", 13);
}
"#,
        )
    });
    let exe = app(
        &mut t,
        r#"
#include <stdlib.h>
#include <unistd.h>
static __attribute__((noreturn)) void unexpected(void) {
    static const char message[] = "allocator called during startup\n";
    write(2, message, sizeof message - 1);
    _exit(1);
}
void *malloc(size_t size) {unexpected();}
void *calloc(size_t items, size_t size) {unexpected();}
void *realloc(void *ptr, size_t size) {unexpected();}
void free(void *ptr) {unexpected();}
int main(void) {return 0;}
"#,
        &[],
        &["-rdynamic"],
    );
    let mut command = Command::new(exe);
    command.env_clear();
    if let Some((key, path)) = mode.zip(extra) {
        command.env(key, path);
    }
    let output = output_ok(&mut command, "start a program whose allocator rejects calls");
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(stderr.contains("audit ready\n"), mode == Some("LD_AUDIT"), "{stderr}");
    assert_eq!(stderr.contains("module ready\n"), mode.is_some(), "{stderr}");
}

#[test]
fn tst_rtld_no_malloc() {
    no_malloc(None);
}

#[test]
fn tst_rtld_no_malloc_audit() {
    no_malloc(Some("LD_AUDIT"));
}

#[test]
fn tst_rtld_no_malloc_preload() {
    no_malloc(Some("LD_PRELOAD"));
}

#[test]
fn tst_relsort1() {
    let mut t = TestDir::new();
    let bottom_obj = t.obj(
        "floor.c",
        "#include <math.h>\nint cmp(double value) {return floor(value) != 0.0;}",
        &["-fPIC", "-fno-builtin-floor"],
    );
    let bottom = link(&t, "floor.so", &[&bottom_obj], &["-shared", "-Wl,-soname,floor.so", "-lm"]);
    let top = shared(&mut t, "top.so", "int cmp(double); int call_floor(void) {return cmp(1.2) && !cmp(0.2);}");
    let exe = app(
        &mut t,
        "int call_floor(void); int main(void) {return !call_floor();}",
        &[&top, &bottom],
        &["-Wl,-z,now,-rpath,$ORIGIN", "-lm"],
    );
    assert!(run(&exe).is_empty());
}

fn invalid_dlopen(t: &mut TestDir) -> PathBuf {
    let object = t.obj(
        "relocatable.c",
        "/* C source of ordinary length, intentionally passed to dlopen as a negative test. */
int test(void) {return 42;}",
        &["-fPIC"],
    );
    assert_eq!(object, t.path("relocatable.o"));
    app(
        t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
static int rejected(const char *path, const char *expected) {
    if (dlopen(path, RTLD_LAZY)) return 0;
    const char *error = dlerror();
    if (!error || !strstr(error, expected)) {fprintf(stderr, "%s\n", error ? error : "dlerror is empty"); return 0;}
    return 1;
}
int main(void) {
    if (!rejected("$ORIGIN/relocatable.o", "only ET_DYN and ET_EXEC")) return 1;
    for (int i = 0; i < 5; ++i) {
        if (!rejected("./relocatable.c", "invalid ELF header")) return 2;
        if (!rejected("$ORIGIN/relocatable.o", "only ET_DYN and ET_EXEC")) return 3;
    }
    puts("10 rejected");
    return 0;
}
"#,
        &[],
        &["-ldl"],
    )
}

#[test]
fn tst_leaks1() {
    let mut t = TestDir::new();
    let exe = invalid_dlopen(&mut t);
    let out = Command::new(exe).current_dir(t.dir.path()).checked_as("repeat rejected dlopen calls");
    assert_eq!(out.stdout, b"10 rejected\n");
}

fn valgrind() -> Option<Command> {
    match Command::new("valgrind").arg("--version").output() {
        Ok(out) if out.status.success() => {
            let mut command = Command::new("valgrind");
            let probe = command.args(["--quiet", "/bin/true"]).output().unwrap();
            if !probe.status.success() {
                let error = String::from_utf8_lossy(&probe.stderr);
                if error.contains("A must-be-redirected function") {
                    eprintln!("skipping glibc memory check: valgrind requires matching glibc debug symbols");
                    return None;
                }
                panic!("valgrind startup failed: {error}");
            }
            let mut command = Command::new("valgrind");
            command.args(["--quiet", "--error-exitcode=31", "--leak-check=full", "--errors-for-leak-kinds=definite"]);
            Some(command)
        }
        _ => {
            eprintln!("skipping glibc memory check: valgrind unavailable");
            None
        }
    }
}

#[test]
fn tst_leaks1_mem() {
    let Some(mut command) = valgrind() else { return };
    let mut t = TestDir::new();
    let exe = invalid_dlopen(&mut t);
    let output = output_ok(command.current_dir(t.dir.path()).arg(exe), "check rejected dlopen calls under Memcheck");
    assert_eq!(output.stdout, b"10 rejected\n");
}

fn locale_fixture(t: &mut TestDir) -> PathBuf {
    app(
        t,
        r#"
#include <errno.h>
#include <libintl.h>
#include <locale.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 2 || !setlocale(LC_ALL, "")) return 1;
    if (!bindtextdomain("translit", "") || !textdomain("translit")) return 2;
    char *path = realpath(argv[0], NULL);
    if (!path) return 3;
    printf("bin: %s\nld.so: %s\n", path, argv[1]);
    free(path);
    return 0;
}
"#,
        &[],
        &[],
    )
}

fn interpreter(exe: &Path) -> PathBuf {
    let headers = readelf_stdout(&["-Wl"], exe);
    let path = headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'));
    PathBuf::from(path.unwrap_or_else(|| panic!("no PT_INTERP: {headers}")))
}

#[test]
fn valgrind_test() {
    let mut t = TestDir::new();
    let exe = locale_fixture(&mut t);
    let loader = interpreter(&exe);
    let out = Command::new(&exe).env("LC_ALL", "C").arg(&loader).checked_as("run locale and gettext smoke fixture");
    let expected = format!("bin: {}\nld.so: {}\n", exe.display(), loader.display());
    assert_eq!(out.stdout, expected.as_bytes());
}

#[test]
fn tst_valgrind_smoke() {
    let Some(mut command) = valgrind() else { return };
    let mut t = TestDir::new();
    let exe = locale_fixture(&mut t);
    let loader = interpreter(&exe);
    let out = output_ok(command.env("LC_ALL", "C").arg(&loader).args([&exe, &loader]), "run loader in Memcheck");
    let expected = format!("bin: {}\nld.so: {}\n", exe.display(), loader.display());
    assert_eq!(out.stdout, expected.as_bytes());
}

#[test]
fn tst_sprof_basic() {
    let mut t = TestDir::new();
    let library = shared(&mut t, "profile.so", "int recorded(int value) {return value ^ 17;}");
    let exe = app(
        &mut t,
        r#"
int recorded(int);
int main(void) {
    for (int i = 0; i < 50; ++i)
        if (recorded(i) != (i ^ 17)) return 1;
    return 0;
}
"#,
        &[&library],
        &["-Wl,-z,lazy,-rpath,$ORIGIN"],
    );
    let out = Command::new(exe)
        .env_clear()
        .env("LD_PROFILE", "profile.so")
        .env("LD_PROFILE_OUTPUT", t.dir.path())
        .checked_as("profile a Bald-linked shared object");
    assert!(out.stderr.is_empty());
    let profile = t.path("profile.so.profile");
    let bytes = std::fs::read(&profile).unwrap();
    assert!(bytes.len() > 128 && bytes.iter().any(|&byte| byte != 0));
    if Command::new("sprof").arg("--version").output().is_ok_and(|out| out.status.success()) {
        Command::new("sprof").arg("-p").arg(library).arg(profile).checked_as("print the loader's profile");
    }
}

#[test]
fn noload_mem() {
    let mut t = TestDir::new();
    shared(&mut t, "noload.so", "int value(void) {return 42;}");
    let exe = app(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(void) {
    for (int i = 0; i < 32; ++i) {
        if (dlopen("$ORIGIN/noload.so", RTLD_NOLOAD | RTLD_LAZY)) return 1;
        void *loaded = dlopen("$ORIGIN/noload.so", RTLD_NOW);
        if (!loaded) return 2;
        void *again = dlopen("$ORIGIN/noload.so", RTLD_NOLOAD | RTLD_LAZY);
        if (again != loaded || dlclose(again) || dlclose(loaded)) return 3;
    }
    puts("NOLOAD state verified");
    return 0;
}
"#,
        &[],
        &["-ldl"],
    );
    assert_eq!(run(&exe), "NOLOAD state verified\n");
    if let Some(mut tool) = valgrind() {
        let out = output_ok(tool.arg(exe), "check NOLOAD loading and cleanup under Memcheck");
        assert_eq!(out.stdout, b"NOLOAD state verified\n");
    }
}

fn static_tls_allocation(limited: bool) {
    skip_unless!(
        glibc_static_available(),
        "skipping static TLS allocation: static glibc development files unavailable"
    );
    let mut t = TestDir::new();
    let image = app(
        &mut t,
        r#"
#include <stdio.h>
static volatile __thread unsigned char big[16 * 1024 * 1024];
int main(void) {
    big[0] = 10;
    big[sizeof big - 1] = 32;
    if (big[0] + big[sizeof big - 1] != 42) return 1;
    puts("TLS ready");
    return 0;
}
"#,
        &[],
        &["-static", "-no-pie"],
    );
    let headers = readelf_stdout(&["-Wl"], &image);
    let tls = headers.lines().find(|line| line.trim_start().starts_with("TLS ")).unwrap();
    let mem_size = tls.split_whitespace().nth(5).unwrap().trim_start_matches("0x");
    assert!(u64::from_str_radix(mem_size, 16).unwrap() >= 16 * 1024 * 1024, "{tls}");
    assert_eq!(run(&image), "TLS ready\n");
    if limited {
        let output = Command::new("/bin/sh")
            .args(["-c", "ulimit -v 8192 || exit 64; exec \"$1\"", "tls-limit"])
            .arg(image)
            .output()
            .unwrap();
        let message = String::from_utf8_lossy(&output.stderr);
        assert_ne!(output.status.code(), Some(64), "setting the fixture memory limit failed: {message}");
        assert!(!output.status.success() && output.stdout.is_empty(), "{message}");
        assert!(message.to_ascii_lowercase().contains("tls"), "{message}");
    }
}

#[test]
fn tst_tls_allocation_failure_static() {
    static_tls_allocation(false);
}

#[test]
fn tst_tls_allocation_failure_static_patched() {
    static_tls_allocation(true);
}

#[test]
fn vismain() {
    let mut t = TestDir::new();
    let mut libraries = Vec::new();
    for (index, local, in_module, intercept) in [(1, 4, 10, 30), (2, 8, 20, 40)] {
        libraries.push(shared(
            &mut t,
            &format!("visibility{index}.so"),
            &format!(
                r#"
#define PROTECTED __attribute__((visibility("protected")))
typedef int (*function)(void);
PROTECTED int local(void) {{return {local};}}
PROTECTED int in_module(void) {{return {in_module};}}
PROTECTED int intercept(void) {{return {intercept};}}
function local{index}(void) {{return local;}}
function module{index}(void) {{return in_module;}}
function intercept{index}(void) {{return intercept;}}
int call{index}(void) {{return local() + in_module() + intercept();}}
"#
            ),
        ));
    }
    let preload = shared(&mut t, "intercept.so", "int intercept(void) {return 100;}");
    let executable = app(
        &mut t,
        r#"
#include <stdio.h>
typedef int (*function)(void);
__attribute__((visibility("protected"))) int local(void) {return 1;}
int in_module(void), intercept(void);
function local1(void), local2(void), module1(void), module2(void), intercept1(void), intercept2(void);
int call1(void), call2(void);
int main(void) {
    if (local == local1() || local == local2() || local1() == local2()) return 1;
    if (in_module != module1() || in_module == module2()) return 2;
    if (intercept == intercept1() || intercept == intercept2() || intercept1() == intercept2()) return 3;
    printf("%d %d %d %d %d\n", local(), in_module(), intercept(), call1(), call2());
    return 0;
}
"#,
        &[&libraries[0], &libraries[1]],
        &["-pie", "-Wl,-rpath,$ORIGIN"],
    );
    let out = Command::new(executable).env("LD_PRELOAD", preload).checked_as("check protected function binding");
    assert_eq!(out.stdout, b"1 10 100 44 68\n");
}

#[test]
fn tst_dl_addr_inside_object() {
    let mut t = TestDir::new();
    let image = shared(&mut t, "ranges.so", "int marker(void) {return 42;} char content[4096];");
    let executable = app(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
static int trace(struct dl_phdr_info *info, size_t bytes, void *output) {
    uintptr_t *bounds = output;
    if (info->dlpi_addr != bounds[0]) return 0;
    for (unsigned i = 0; i < info->dlpi_phnum; ++i) {
        const ElfW(Phdr) *segment = &info->dlpi_phdr[i];
        if (segment->p_type != PT_LOAD) continue;
        uintptr_t start = info->dlpi_addr + segment->p_vaddr, end = start + segment->p_memsz;
        if (start < bounds[1]) bounds[1] = start;
        if (end > bounds[2]) bounds[2] = end;
    }
    return 1;
}
static int belongs(uintptr_t address, void *base) {
    Dl_info info;
    return dladdr((void *)address, &info) && info.dli_fbase == base;
}
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *handle = dlopen(argv[1], RTLD_NOW);
    if (!handle) return 2;
    void *symbol = dlsym(handle, "marker");
    Dl_info info;
    if (!symbol || !dladdr(symbol, &info)) return 3;
    uintptr_t bounds[3] = {(uintptr_t)info.dli_fbase, UINTPTR_MAX, 0};
    dl_iterate_phdr(trace, bounds);
    if (bounds[1] == UINTPTR_MAX || bounds[2] <= bounds[1]) return 4;
    uintptr_t page = sysconf(_SC_PAGESIZE);
    uintptr_t end = (bounds[2] + page - 1) / page * page;
    if (!belongs(bounds[1], info.dli_fbase) || !belongs(bounds[2]-1, info.dli_fbase)) return 5;
    if (belongs(bounds[1]-1, info.dli_fbase) || belongs(end, info.dli_fbase)) return 6;
    puts("object extents");
    return dlclose(handle);
}
"#,
        &[],
        &["-ldl"],
    );
    let out = Command::new(executable).arg(image).checked_as("check dladdr at ELF load boundaries");
    assert_eq!(out.stdout, b"object extents\n");
}

#[test]
fn tst_big_note() {
    let mut t = TestDir::new();
    let marker = t.obj(
        "note.S",
        r#"
.section .note.fixture,"a",@note
.balign 4
.long 5, 65536, 1
.asciz "BALD"
.balign 4
.zero 65536
.text
.globl answer
.type answer,@function
answer:
    mov $42, %eax
    ret
.size answer,.-answer
.section .note.GNU-stack,"",@progbits
"#,
        &[],
    );
    let library = link(&t, "note.so", &[&marker], &["-shared", "-nostdlib", "-Wl,-soname,note.so"]);
    let phdr = readelf_stdout(&["-Wl"], &library);
    assert!(
        phdr.lines().any(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            fields.first() == Some(&"NOTE")
                && u64::from_str_radix(fields[4].trim_start_matches("0x"), 16).is_ok_and(|size| size >= 65536)
        }),
        "{phdr}"
    );
    let exe =
        app(&mut t, "int answer(void); int main(void) {return answer() != 42;}", &[&library], &["-Wl,-rpath,$ORIGIN"]);
    assert!(run(&exe).is_empty());
}
