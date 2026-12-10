//! Loader tunables and GNU_STACK policy on Bald-linked fixtures.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::with_bald;
use std::path::{Path, PathBuf};
use std::process::Command;

fn program(t: &mut TestDir, source: &str, dep: Option<&Path>, flags: &[&str]) -> PathBuf {
    let main = t.obj("main.c", source, &["-fPIE"]);
    let exe = t.path("program");
    output_ok(
        with_bald("cc", t).arg(main).args(dep).args(flags).args(["-Wl,-rpath,$ORIGIN", "-ldl", "-o"]).arg(&exe),
        "link loader policy program",
    );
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
    let out = output_ok(
        Command::new(loader).env_clear().env("GLIBC_TUNABLES", values).arg("--list-tunables"),
        "query loader tunables",
    );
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
    if !listing(&ld, "").contains("glibc.rtld.enable_secure:") {
        eprintln!("skipping simulated secure startup: loader has no enable_secure tunable");
        return;
    }
    for (input, expect_secure, expect_check) in [
        ("glibc.rtld.enable_secure=1:glibc.malloc.check=2", "1\n", 0),
        ("glibc.malloc.check=2:glibc.rtld.enable_secure=1", "1\n", 0),
        ("glibc.rtld.enable_secure=0:glibc.malloc.check=2", "0\n", 2),
    ] {
        let output = output_ok(
            Command::new(&image).env_clear().env("GLIBC_TUNABLES", input),
            "report libc secure execution state",
        );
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
    if !listing(&ld, "").contains("glibc.rtld.enable_secure:") {
        eprintln!("skipping simulated secure environment: loader has no enable_secure tunable");
        return;
    }
    let run = |value| {
        let output = output_ok(
            Command::new(&image).env_clear().env("GLIBC_TUNABLES", value).env("LD_BIND_NOW", "1"),
            "read loader environment and auxv",
        );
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
        output_ok(
            with_bald("cc", &t)
                .args(["-shared", "-Wl,-z,execstack,-soname,request.so"])
                .arg(object)
                .arg("-o")
                .arg(&path),
            "link DSO with an executable stack request",
        );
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
