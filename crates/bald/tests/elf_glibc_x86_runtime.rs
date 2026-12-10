//! x86-64 loader CPU feature cases adapted from glibc's elf registrations.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_libc::glibc_static_available;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::with_bald;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &TestDir, name: &str, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let image = t.path(name);
    output_ok(
        with_bald("cc", t).args(inputs).args(flags).arg("-o").arg(&image),
        &format!("link x86 glibc fixture {name}"),
    );
    image
}

const FEATURES: &[(&str, &str, &str)] = &[
    ("AES", "aes", "aes"),
    ("ADX", "adx", "adx"),
    ("AVX", "avx", "avx"),
    ("AVX2", "avx2", "avx2"),
    ("AVX512F", "avx512f", "avx512f"),
    ("AVX512BW", "avx512bw", "avx512bw"),
    ("AVX512DQ", "avx512dq", "avx512dq"),
    ("AVX512VL", "avx512vl", "avx512vl"),
    ("BMI1", "bmi1", "bmi"),
    ("BMI2", "bmi2", "bmi2"),
    ("CMOV", "cmov", "cmov"),
    ("F16C", "f16c", "f16c"),
    ("FMA", "fma", "fma"),
    ("GFNI", "gfni", "gfni"),
    ("MOVBE", "movbe", "movbe"),
    ("PCLMULQDQ", "pclmulqdq", "pclmul"),
    ("POPCNT", "popcnt", "popcnt"),
    ("SHA", "sha_ni", "sha"),
    ("SSE", "sse", "sse"),
    ("SSE2", "sse2", "sse2"),
    ("SSE3", "pni", "sse3"),
    ("SSSE3", "ssse3", "ssse3"),
    ("SSE4_1", "sse4_1", "sse4.1"),
    ("SSE4_2", "sse4_2", "sse4.2"),
    ("VAES", "vaes", "vaes"),
    ("VPCLMULQDQ", "vpclmulqdq", "vpclmulqdq"),
];

enum Comparison {
    Present,
    Compiler,
    Kernel,
}

fn features(static_link: bool, comparison: Comparison) {
    if static_link && !glibc_static_available() {
        eprintln!("skipping static CPU features: static glibc development files unavailable");
        return;
    }
    let mut t = TestDir::new();
    let mut source = String::from("#include <stdio.h>\n#include <sys/platform/x86.h>\nint main(void) {\n");
    for &(name, _, compiler) in FEATURES {
        writeln!(
            source,
            "printf(\"%d %d %d\\n\", CPU_FEATURE_PRESENT({name}), CPU_FEATURE_ACTIVE({name}),\n\
             !!__builtin_cpu_supports(\"{compiler}\"));"
        )
        .unwrap();
    }
    source.push_str("return 0; }");
    let main = t.obj("features.c", &source, &[]);
    let flags = if static_link { &["-static", "-no-pie"][..] } else { &["-pie"][..] };
    let exe = link(&t, "features", &[&main], flags);
    let out = output_ok(Command::new(exe).env_remove("GLIBC_TUNABLES"), "read glibc x86 feature cache");
    let out = String::from_utf8(out.stdout).unwrap();
    let kernel = std::fs::read_to_string("/proc/cpuinfo").unwrap();
    let flags: BTreeSet<_> = kernel
        .lines()
        .find_map(|line| {
            let (key, value) = line.split_once(':')?;
            (key.trim() == "flags").then_some(value)
        })
        .unwrap()
        .split_whitespace()
        .collect();
    assert_eq!(out.lines().count(), FEATURES.len());
    for (&(name, flag, _), line) in FEATURES.iter().zip(out.lines()) {
        let bits = line.split_whitespace().map(|bit| bit == "1").collect::<Vec<_>>();
        let [present, active, compiler] = bits[..] else { panic!("{line}") };
        if name == "SSE2" {
            assert!(present && active, "glibc must expose the x86-64 baseline");
        }
        assert!(!active || present, "{name} is active without being present");
        match comparison {
            Comparison::Present => {}
            Comparison::Compiler => assert_eq!(active, compiler, "{name} ({line})"),
            Comparison::Kernel => {
                // The kernel may omit flags for present but unusable features.
                let found = flags.contains(flag);
                if found || active {
                    assert_eq!(present, found, "{name} ({flag}, {line})");
                }
            }
        }
    }
}

macro_rules! cpu_cases {
    ($($name:ident: $static:literal, $compare:ident;)*) => {
        $(
            #[test]
            fn $name() {
                features($static, Comparison::$compare);
            }
        )*
    };
}

cpu_cases! {
    tst_get_cpu_features: false, Present;
    tst_get_cpu_features_static: true, Present;
    tst_cpu_features_cpuinfo: false, Kernel;
    tst_cpu_features_cpuinfo_static: true, Kernel;
    tst_cpu_features_supports: false, Compiler;
    tst_cpu_features_supports_static: true, Compiler;
}

#[test]
fn tst_platform_1() {
    let mut t = TestDir::new();
    std::fs::create_dir(t.path("x86_64")).unwrap();
    let normal = t.obj("normal.c", "int preload(void) {return -1;}", &["-fPIC", "-mno-avx"]);
    let preload = t.obj("preload.c", "int preload(void) {return 0x1234;}", &["-fPIC", "-mno-avx"]);
    let base = link(&t, "normal.so", &[&normal], &["-shared", "-Wl,-soname,normal.so"]);
    link(&t, "x86_64/masked.so", &[&preload], &["-shared", "-Wl,-soname,masked.so"]);
    let main = t.obj(
        "main.c",
        "#include <stdio.h>\nint preload(void); int main(void) {printf(\"%x\\n\", preload());}",
        &["-fPIE", "-mno-avx"],
    );
    let exe = link(&t, "platform", &[&main, &base], &["-pie", "-Wl,-rpath,$ORIGIN"]);
    let out = output_ok(
        Command::new(exe)
            .env("GLIBC_TUNABLES", "glibc.cpu.hwcaps=-AVX512F,-AVX2")
            .env("LD_PRELOAD", t.path("$PLATFORM/masked.so")),
        "expand PLATFORM in preload path",
    );
    assert_eq!(out.stdout, b"1234\n");
}

#[test]
fn tst_isa_level_1() {
    let mut t = TestDir::new();
    for (level, flags) in [("base", 1), ("v2", 3), ("v3", 7), ("v4", 15)] {
        let source = format!(
            r#"
.pushsection .note.gnu.property,"a",@note
.p2align 3
.long 4,16,5
.asciz "GNU"
.long 0xc0008002,4,{flags},0
.popsection
.text
.globl check
.type check,@function
check:
    endbr64
    mov $42,%eax
    ret
.section .note.GNU-stack,"",@progbits
"#
        );
        let object = t.obj(&format!("{level}.s"), &source, &[]);
        let so = link(&t, &format!("{level}.so"), &[&object], &["-shared", "-nostdlib"]);
        let notes = readelf_stdout(&["-Wn"], &so);
        assert!(notes.contains("x86 ISA needed: x86-64-baseline"), "{notes}");
        if level != "base" {
            assert!(notes.contains(&format!("x86-64-{level}")), "{notes}");
        }
    }
    let object = t.obj(
        "open.c",
        r#"
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv) {
    printf("%d %d %d\n", !!__builtin_cpu_supports("x86-64-v2"),
           !!__builtin_cpu_supports("x86-64-v3"), !!__builtin_cpu_supports("x86-64-v4"));
    for (int i=1; i<argc; ++i) {
        void *handle = dlopen(argv[i], RTLD_LAZY);
        if (handle) {
            int (*check)(void) = dlsym(handle, "check");
            if (!check) return 1;
            printf("%d\n", check());
            if (dlclose(handle)) return 2;
        } else {
            puts(dlerror());
        }
    }
    return 0;
}
"#,
        &["-fPIE"],
    );
    let exe = link(&t, "isa-level", &[&object], &["-pie", "-ldl", "-Wl,-rpath,$ORIGIN"]);
    let out = output_ok(
        Command::new(exe).args(["base.so", "v2.so", "v3.so", "v4.so"]).env_remove("GLIBC_TUNABLES"),
        "load DSOs with different ISA requirements",
    );
    let trace = String::from_utf8(out.stdout).unwrap();
    let rows = trace.lines().collect::<Vec<_>>();
    assert_eq!(rows.len(), 5, "{trace}");
    assert_eq!(rows[1], "42", "{trace}");
    let levels = rows[0].split_whitespace().collect::<Vec<_>>();
    assert_eq!(levels.len(), 3, "{trace}");
    for (row, supported) in rows[2..].iter().zip(levels) {
        if supported == "1" {
            assert_eq!(*row, "42", "{trace}");
        } else {
            assert!(row.contains("ISA level is lower than required"), "{trace}");
        }
    }
}
