//! Loader tunables and GNU_STACK policy on Bald-linked fixtures.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::Command;

fn program(t: &mut TestDir, source: &str, dep: Option<&Path>, flags: &[&str]) -> PathBuf {
    let main = t.obj("main.c", source, &["-fPIE"]);
    let exe = t.path("program");
    with_bald("cc", t)
        .arg(main)
        .args(dep)
        .args(flags)
        .args(["-Wl,-rpath,$ORIGIN", "-ldl", "-o"])
        .arg(&exe)
        .checked_as("link loader policy program");
    exe
}

fn loader(image: &Path) -> PathBuf {
    let headers = readelf_stdout(&["-Wl"], image);
    let path = headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("[Requesting program interpreter: ")?.strip_suffix(']'));
    PathBuf::from(path.unwrap_or_else(|| panic!("PT_INTERP missing: {headers}")))
}

fn listing(loader: &Path, values: &str) -> String {
    let out = Command::new(loader)
        .env_clear()
        .env("GLIBC_TUNABLES", values)
        .arg("--list-tunables")
        .checked_as("query loader tunables");
    String::from_utf8(out.stdout).unwrap()
}

fn tunable(listing: &str, name: &str) -> u64 {
    let value = listing
        .lines()
        .find_map(|line| line.split_once(": ").filter(|(key, _)| *key == name))
        .unwrap_or_else(|| panic!("missing tunable {name}"))
        .1
        .split_whitespace()
        .next()
        .unwrap();
    if let Some(hex) = value.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).unwrap()
    } else {
        value.parse().unwrap()
    }
}

#[test]
fn tst_tunables() {
    let mut t = TestDir::new();
    let image = program(&mut t, "int main(void) {return 0;}", None, &[]);
    let ld = loader(&image);
    let tests = [
        ("glibc.malloc.check=2", (2, 0, 0)),
        ("glibc.malloc.check=2:glibc.malloc.mmap_threshold=4096", (2, 4096, 0)),
        ("glibc.malloc.mmap_threshold=-1", (0, u64::MAX, 0)),
        ("glibc.malloc.check=2::glibc.malloc.mmap_threshold=4096", (2, 4096, 0)),
        ("glibc.malloc.check=:glibc.malloc.mmap_threshold=4096", (0, 4096, 0)),
        ("glibc.malloc.check=1:glibc.malloc.check=2", (2, 0, 0)),
        ("glibc.malloc.check=2:glibc.malloc.check=1", (1, 0, 0)),
        ("glibc.malloc.perturb=0x800", (0, 0, 0)),
        ("glibc.malloc.perturb=0x55", (0, 0, 0x55)),
        ("glibc.malloc.invalid=2:glibc.malloc.check=1", (1, 0, 0)),
        ("not_valid.malloc.check=2:glibc.malloc.mmap_threshold=4096", (0, 4096, 0)),
    ];
    for (values, expected) in tests {
        let out = listing(&ld, values);
        let observed = (
            tunable(&out, "glibc.malloc.check"),
            tunable(&out, "glibc.malloc.mmap_threshold"),
            tunable(&out, "glibc.malloc.perturb"),
        );
        assert_eq!(observed, expected, "{values}");
    }
}

#[test]
fn tst_tunables_enable_secure() {
    let mut t = TestDir::new();
    let image = program(
        &mut t,
        "#include <stdio.h>\nextern int __libc_enable_secure;\nint main(void) {printf(\"%d\\n\", __libc_enable_secure);}",
        None,
        &[],
    );
    let ld = loader(&image);
    skip_unless!(
        listing(&ld, "").contains("glibc.rtld.enable_secure:"),
        "skipping simulated secure startup: loader has no enable_secure tunable"
    );
    for (input, expect_secure, expect_check) in [
        ("glibc.rtld.enable_secure=1:glibc.malloc.check=2", "1\n", 0),
        ("glibc.malloc.check=2:glibc.rtld.enable_secure=1", "1\n", 0),
        ("glibc.rtld.enable_secure=0:glibc.malloc.check=2", "0\n", 2),
    ] {
        let output = Command::new(&image)
            .env_clear()
            .env("GLIBC_TUNABLES", input)
            .checked_as("report libc secure execution state");
        assert_eq!(output.stdout, expect_secure.as_bytes(), "{input}");
        let out = listing(&ld, input);
        assert_eq!(tunable(&out, "glibc.malloc.check"), expect_check, "{input}");
    }
}

#[test]
fn tst_tunables_enable_secure_env() {
    let mut t = TestDir::new();
    let image = program(
        &mut t,
        r#"
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
int main(void) {
    printf("%d %d %lu %lu %lu %lu\n",
           getenv("GLIBC_TUNABLES") != NULL, getenv("LD_BIND_NOW") != NULL,
           getauxval(AT_PHENT), getauxval(AT_PHNUM), getauxval(AT_PAGESZ), getauxval(AT_HWCAP));
    return 0;
}
"#,
        None,
        &[],
    );
    let ld = loader(&image);
    skip_unless!(
        listing(&ld, "").contains("glibc.rtld.enable_secure:"),
        "skipping simulated secure environment: loader has no enable_secure tunable"
    );
    let run = |value| {
        let output = Command::new(&image)
            .env_clear()
            .env("GLIBC_TUNABLES", value)
            .env("LD_BIND_NOW", "1")
            .checked_as("read loader environment and auxv");
        String::from_utf8(output.stdout).unwrap()
    };
    let normal = run("glibc.rtld.enable_secure=0");
    let secure = run("glibc.rtld.enable_secure=1");
    assert!(normal.starts_with("1 1 "));
    assert_eq!(secure, format!("0 0 {}", normal.strip_prefix("1 1 ").unwrap()));
}

const STACK_PROGRAM: &str = r#"
#include <stdio.h>
#include <string.h>
#include <dlfcn.h>
static int stack_executable(void) {
    FILE *maps = fopen("/proc/self/maps", "r");
    if (!maps) return -1;
    char line[512], permissions[5];
    while (fgets(line, sizeof line, maps)) {
        if (strstr(line, "[stack]") && sscanf(line, "%*s %4s", permissions) == 1) {
            fclose(maps);
            return permissions[2] == 'x';
        }
    }
    fclose(maps);
    return -1;
}
int main(int argc, char **argv) {
    int stack = stack_executable();
    if (stack < 0) return 1;
    printf("stack: %d\n", stack);
#if CALL_NEEDED
    int answer(void);
    if (answer() != 42) return 2;
#elif CALL_DLOPEN
    void *handle = dlopen("$ORIGIN/request.so", RTLD_NOW);
    if (handle) {
        int (*answer)(void) = dlsym(handle, "answer");
        if (!answer || answer() != 42 || dlclose(handle)) return 3;
        puts("loaded");
    } else {
        const char *error = dlerror();
        if (!error || !strstr(error, "executable stack")) return 4;
        puts("rejected");
    }
#endif
    return 0;
}
"#;

#[derive(Clone, Copy)]
enum StackSource {
    Program,
    Needed,
    Dlopen,
    Default,
}

fn stack_policy(source: StackSource, static_link: bool, option: &str) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping static GNU_STACK policy: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let needs_dso = matches!(source, StackSource::Needed | StackSource::Dlopen);
    let dso = if needs_dso {
        let object = t.obj("request.c", "int answer(void) {return 42;}", &["-fPIC"]);
        let path = t.path("request.so");
        with_bald("cc", &t)
            .args(["-shared", "-Wl,-z,execstack,-soname,request.so"])
            .arg(object)
            .arg("-o")
            .arg(&path)
            .checked_as("link DSO with an executable stack request");
        Some(path)
    } else {
        None
    };
    let needed = matches!(source, StackSource::Needed);
    let dlopen = matches!(source, StackSource::Dlopen);
    let requests = matches!(source, StackSource::Program);
    let flags = [
        if static_link { "-static" } else { "-pie" },
        if requests { "-Wl,-z,execstack" } else { "-Wl,-z,noexecstack" },
    ];
    let input =
        format!("#define CALL_NEEDED {}\n#define CALL_DLOPEN {}\n{STACK_PROGRAM}", u8::from(needed), u8::from(dlopen));
    let exe = program(&mut t, &input, dso.as_deref().filter(|_| needed), &flags);
    for (image, executable) in std::iter::once((exe.as_path(), requests)).chain(dso.as_deref().map(|dso| (dso, true))) {
        let headers = readelf_stdout(&["-Wl"], image);
        let stack = headers.lines().find(|line| line.contains("GNU_STACK")).unwrap();
        assert_eq!(stack.split_whitespace().any(|field| field == "RWE"), executable, "{stack}");
    }
    let sys = if static_link { PathBuf::from("/lib64/ld-linux-x86-64.so.2") } else { loader(&exe) };
    let supported = listing(&sys, "").contains("glibc.rtld.execstack:");
    if !supported && !option.is_empty() {
        eprintln!("skipping executable stack tunable: loader lacks glibc.rtld.execstack");
        return;
    }
    let output = Command::new(exe).env_clear().env("GLIBC_TUNABLES", option).output().unwrap();
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    if option.ends_with("=0") {
        assert!(!output.status.success() && diagnostic.contains("executable stack"), "{diagnostic}");
    } else {
        assert!(output.status.success(), "{diagnostic}");
        let observed = String::from_utf8(output.stdout).unwrap();
        if dlopen {
            let expected = if option.ends_with("=2") {
                "stack: 1\nloaded\n"
            } else if supported {
                "stack: 0\nrejected\n"
            } else {
                "stack: 0\nloaded\n"
            };
            assert_eq!(observed, expected);
        } else {
            let executable = requests || needed || option.ends_with("=2");
            assert_eq!(observed, format!("stack: {}\n", u8::from(executable)));
        }
    }
}

macro_rules! stack_cases {
    ($($test:ident: $source:ident, $static:literal, $option:literal;)*) => {
        $(
            #[test]
            fn $test() {
                stack_policy(StackSource::$source, $static, $option);
            }
        )*
    };
}

stack_cases! {
    tst_execstack: Dlopen, false, "";
    tst_execstack_tunable: Dlopen, false, "glibc.rtld.execstack=2";
    tst_execstack_needed: Needed, false, "";
    tst_execstack_needed_noexecstack: Needed, false, "glibc.rtld.execstack=0";
    tst_execstack_prog: Program, false, "";
    tst_execstack_prog_noexecstack: Program, false, "glibc.rtld.execstack=0";
    tst_execstack_prog_static: Program, true, "";
    tst_execstack_prog_static_noexecstack: Program, true, "glibc.rtld.execstack=0";
    tst_execstack_prog_static_tunable: Default, true, "glibc.rtld.execstack=2";
}

#[test]
fn tst_decorate_maps() {
    let mut t = TestDir::new();
    let image = program(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static pthread_barrier_t barrier;
static void *worker(void *unused) {
    pthread_barrier_wait(&barrier);
    pthread_barrier_wait(&barrier);
    return NULL;
}
static int snapshot(void) {
    FILE *maps = fopen("/proc/self/maps", "r");
    if (!maps) return 1;
    char line[512];
    int stack = 0, malloc = 0;
    while (fgets(line, sizeof line, maps)) {
        if (strstr(line, "glibc: pthread stack")) ++stack;
        if (strstr(line, "glibc: malloc")) ++malloc;
    }
    fclose(maps);
    printf("%d %d\n", stack, malloc);
    return 0;
}
int main(void) {
    volatile char *p = malloc(2 * 1024 * 1024);
    if (!p) return 1;
    p[0] = 42;
    pthread_t thread;
    if (pthread_barrier_init(&barrier, NULL, 2) || pthread_create(&thread, NULL, worker, NULL)) return 2;
    pthread_barrier_wait(&barrier);
    int result = snapshot();
    pthread_barrier_wait(&barrier);
    if (pthread_join(thread, NULL)) return 3;
    free((void *)p);
    return result;
}
"#,
        None,
        &["-pthread"],
    );
    let ld = loader(&image);
    skip_unless!(
        listing(&ld, "").contains("glibc.mem.decorate_maps:"),
        "skipping mapping decoration: loader lacks glibc.mem.decorate_maps"
    );
    let run = |enabled| {
        let out = Command::new(&image)
            .env_clear()
            .env("GLIBC_TUNABLES", format!("glibc.mem.decorate_maps={enabled}"))
            .checked_as("read glibc process mapping annotations");
        String::from_utf8(out.stdout).unwrap()
    };
    assert_eq!(run(0), "0 0\n");
    let out = run(1);
    let fields: Vec<u32> = out.split_whitespace().map(|field| field.parse().unwrap()).collect();
    // Kernels without PR_SET_VMA_ANON_NAME leave both counters at zero.
    let probe = t.obj(
        "probe.c",
        r#"
#define _GNU_SOURCE
#include <sys/mman.h>
#include <sys/prctl.h>
int main(void) {
    void *p = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 2;
    return prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, p, 4096, "bald") != 0;
}
"#,
        &["-fPIE"],
    );
    let support = t.path("probe");
    with_bald("cc", &t).arg(probe).arg("-o").arg(&support).checked_as("link mapping annotation probe");
    if Command::new(support).status().unwrap().success() {
        assert_eq!(fields[0], 1, "{out}");
        assert!(fields[1] > 0, "{out}");
    } else {
        assert_eq!(fields, [0, 0]);
    }
}

fn map_32bit(tunable_mode: bool, alignment: bool) {
    let mut t = TestDir::new();
    let object = t.obj(
        "library.c",
        "#include <stdint.h>\nstatic int marker; uintptr_t address(void) {return (uintptr_t)&marker;}",
        &["-fPIC"],
    );
    let library = t.path("mapping.so");
    let mut link = with_bald("cc", &t);
    link.args(["-shared", "-Wl,-soname,mapping.so"]).arg(object);
    if alignment {
        link.arg("-Wl,-z,max-page-size=0x200000");
    }
    output_ok(link.arg("-o").arg(&library), "link executable mapping test DSO");
    let image = program(
        &mut t,
        r#"
#include <stdio.h>
#include <stdint.h>
uintptr_t address(void);
int main(void) {printf("%lu %lu\n", (unsigned long)(uintptr_t)&main, (unsigned long)address());}
"#,
        Some(&library),
        &["-no-pie"],
    );
    let ld = loader(&image);
    if tunable_mode && !listing(&ld, "").contains("glibc.cpu.prefer_map_32bit_exec:") {
        eprintln!("skipping low address hint: loader lacks the mapping tunable");
        return;
    }
    let mut child = Command::new(image);
    child.env_clear();
    if tunable_mode {
        child.env("GLIBC_TUNABLES", "glibc.cpu.prefer_map_32bit_exec=1");
    } else {
        child.env("LD_PREFER_MAP_32BIT_EXEC", "1");
    }
    let output = output_ok(&mut child, "run with low executable mapping preference");
    let text = String::from_utf8(output.stdout).unwrap();
    let addresses: Vec<_> = text.split_whitespace().map(|value| value.parse::<u64>().unwrap()).collect();
    assert_eq!(addresses.len(), 2, "{text}");
    assert!(addresses.iter().all(|address| *address > 0 && *address < 0xffff_ffff), "{text}");
}

#[test]
fn tst_map_32bit_1a() {
    map_32bit(false, false);
}

#[test]
fn tst_map_32bit_1b() {
    map_32bit(true, false);
}

#[test]
fn tst_map_32bit_2() {
    map_32bit(false, true);
}

#[test]
fn tst_hwcap_tunables() {
    let mut t = TestDir::new();
    let image = program(
        &mut t,
        r#"
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <sys/platform/x86.h>
int main(void) {
    unsigned char src[511], dst[511];
    for (int i = 0; i < sizeof src; ++i) src[i] = i ^ 71;
    void *(*volatile copy)(void *, const void *, size_t) = memcpy;
    copy(dst, src, sizeof src);
    if (memcmp(src, dst, sizeof src)) return 1;
    printf("%d %d %d\n", CPU_FEATURE_ACTIVE(AVX), CPU_FEATURE_ACTIVE(AVX2), CPU_FEATURE_ACTIVE(AVX512F));
    return 0;
}
"#,
        None,
        &[],
    );
    for mask in ["-AVX,-AVX2,-AVX512F", ",-,-AVX,,-AVX2,-AVX512F,,"] {
        let out = Command::new(&image)
            .env_clear()
            .env("GLIBC_TUNABLES", format!("glibc.cpu.hwcaps={mask}"))
            .checked_as("check disabled CPU features and memcpy fallback");
        assert_eq!(out.stdout, b"0 0 0\n", "{mask}");
    }
}

fn secure_environment(static_link: bool) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping secure static environment: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let host = program(&mut t, "int main(void) {return 0;}", None, &[]);
    let ld = loader(&host);
    skip_unless!(
        listing(&ld, "").contains("glibc.rtld.enable_secure:"),
        "skipping secure environment: loader lacks glibc.rtld.enable_secure"
    );
    let filtered = [
        "GLIBC_TUNABLES",
        "LD_AUDIT",
        "LD_LIBRARY_PATH",
        "LD_PRELOAD",
        "LD_PROFILE",
        "MALLOC_TRACE",
        "RES_OPTIONS",
        "LD_DEBUG",
        "LD_DEBUG_OUTPUT",
        "LD_BIND_NOW",
    ];
    let names: Vec<_> = filtered.iter().map(|name| format!("\"{name}\"")).collect();
    let source = format!(
        r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {{
    const char *names[] = {{ {} }};
    for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
        if (getenv(names[i])) {{fprintf(stderr, "retained %s\n", names[i]);return 1;}}
    const char *unrelated = getenv("BALD_SECURE_TEST");
    if (!unrelated || strcmp(unrelated, "retained")) return 2;
    puts("secure environment");
    return 0;
}}
"#,
        names.join(", ")
    );
    let flags = if static_link { &["-static", "-no-pie"][..] } else { &[][..] };
    let image = program(&mut t, &source, None, flags);
    let mut command = Command::new(image);
    command
        .env_clear()
        .envs(filtered.into_iter().map(|name| (name, "1")))
        .env("LD_AUDIT", "")
        .env("LD_PRELOAD", "")
        .env("GLIBC_TUNABLES", "glibc.rtld.enable_secure=1")
        .env("BALD_SECURE_TEST", "retained");
    assert_eq!(
        output_ok(&mut command, "verify filtering under simulated secure execution").stdout,
        b"secure environment\n"
    );
}

#[test]
fn tst_env_setuid() {
    secure_environment(false);
}

#[test]
fn tst_env_setuid_static() {
    secure_environment(true);
}

#[test]
fn tst_env_setuid_tunables() {
    let mut t = TestDir::new();
    let image =
        program(&mut t, "#include <stdlib.h>\nint main(void) {return getenv(\"GLIBC_TUNABLES\") != NULL;}", None, &[]);
    let ld = loader(&image);
    skip_unless!(
        listing(&ld, "").contains("glibc.rtld.enable_secure:"),
        "skipping secure tunable parsing: loader lacks glibc.rtld.enable_secure"
    );
    for sample in [
        "glibc.malloc.check=2:glibc.malloc.mmap_threshold=4096",
        "glibc.malloc.check=1:glibc.malloc.check=2",
        "glibc.malloc.perturb=0x55:glibc.malloc.check=2",
        "glibc.malloc.perturb=0x800:glibc.malloc.check=4",
        ":glibc.malloc.garbage=2:glibc.malloc.check=1",
    ] {
        let secure = format!("glibc.rtld.enable_secure=1:{sample}");
        Command::new(&image).env_clear().env("GLIBC_TUNABLES", &secure).checked_as("strip secure tunables");
        let values = listing(&ld, &secure);
        for name in ["glibc.malloc.check", "glibc.malloc.mmap_threshold", "glibc.malloc.perturb"] {
            assert_eq!(tunable(&values, name), 0, "{secure}");
        }
    }
}

#[test]
fn tst_dlopen_sgid() {
    let mut t = TestDir::new();
    let hold = t.path("search");
    std::fs::create_dir(&hold).unwrap();
    let obj = t.obj("marker.c", "int marker(void) {return 42;}", &["-fPIC"]);
    let dso = hold.join("libbald_secure_search.so");
    with_bald("cc", &t)
        .args(["-shared", "-Wl,-soname,libbald_secure_search.so"])
        .arg(obj)
        .arg("-o")
        .arg(dso)
        .checked_as("link isolated secure-search fixture");
    let image = program(
        &mut t,
        r#"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
    void *handle = dlopen("libbald_secure_search.so", RTLD_NOW);
    if (getenv("LD_LIBRARY_PATH")) {
        if (!handle) return 1;
        int (*marker)(void) = dlsym(handle, "marker");
        if (!marker || marker() != 42 || dlclose(handle)) return 2;
        puts("accessible");
    } else {
        const char *error = dlerror();
        if (handle || !error || !strstr(error, "cannot open shared object file")) return 3;
        puts("blocked");
    }
    return 0;
}
"#,
        None,
        &[],
    );
    skip_unless!(
        listing(&loader(&image), "").contains("glibc.rtld.enable_secure:"),
        "skipping secure dlopen search: loader lacks glibc.rtld.enable_secure"
    );
    for (mode, expected) in [("0", &b"accessible\n"[..]), ("1", &b"blocked\n"[..])] {
        let output = Command::new(&image)
            .env_clear()
            .env("LD_LIBRARY_PATH", &hold)
            .env("GLIBC_TUNABLES", format!("glibc.rtld.enable_secure={mode}"))
            .checked_as("check dynamic library search policy under simulated secure execution");
        assert_eq!(output.stdout, expected);
    }
}
