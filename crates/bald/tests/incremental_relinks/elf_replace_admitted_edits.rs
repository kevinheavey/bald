#![cfg(target_os = "linux")]
use crate::support::{gnu_dir, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

/// Links `inputs` (compiled by `driver` from `sources`) with
/// `--incremental` under a cache, applies `edit` to one source, relinks
/// under the cache and links fresh. Returns (patched output, fresh output,
/// relink stats).
fn edit_and_relink(
    driver: &str,
    compile: &[&str],
    sources: &[(&str, &str)],
    edit: (&str, &str),
    objects: &[&str],
    link: &[&str],
) -> (String, String, String) {
    let temp = gnu_dir();
    let dir = temp.path();
    let run_driver = |cache: &str, args: &[&str]| {
        let output = Command::new(driver)
            .current_dir(dir)
            .env("BALD_CACHE", cache)
            .arg(format!("-B{}", dir.display()))
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success(), "{driver} {args:?}: {}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    let mut args = compile.to_vec();
    args.push("-c");
    for &(name, text) in sources {
        std::fs::write(dir.join(name), text).unwrap();
        args.push(name);
    }
    run_driver("0", &args);
    let stats = crate::support::edit_and_relink(dir, run_driver, compile, edit, objects, link);
    (stdout_of(&dir.join("out")), stdout_of(&dir.join("fresh")), stats)
}

const REG_H: &str = "#include <cstdio>\n\
    struct Reg { const char *n; Reg(const char *n) : n(n) { std::printf(\"init %s\\n\", n); } };\n";
const MAIN_CPP: &str = "#include \"reg.h\"\nReg early(\"main\");\nint registry_size();\n\
    int main() { std::printf(\"size %d\\n\", registry_size()); }\n";

/// Adding `init_priority` moves the constructor to another `.init_array`
/// slot: GNU ld constructs `registry` first. The same holds for
/// `constructor(N)`/`destructor(N)` in C and for changing or dropping a
/// priority.
#[test]
fn replace_keeps_initializer_priority_order() {
    skip_unless!(available("g++"), "skipping: g++ not available");
    let registry = "#include \"reg.h\"\nReg registry(\"registry\");\nint registry_size() { return 1; }\n";
    let edited = "#include \"reg.h\"\n__attribute__((init_priority(200))) Reg registry(\"registry\");\n\
                  int registry_size() { return 2; }\n";
    let (patched, fresh, stats) = edit_and_relink(
        "g++",
        &["-O1"],
        &[("reg.h", REG_H), ("main.cpp", MAIN_CPP), ("registry.cpp", registry)],
        ("registry.cpp", edited),
        &["main.o", "registry.o"],
        &[],
    );
    assert_eq!(fresh, "init registry\ninit main\nsize 2\n");
    assert_eq!(patched, fresh, "the patched program runs its initializers out of priority order\n{stats}");
}

/// Under `--export-dynamic` (or a dynamic list / `--export-dynamic-symbol` that
/// names it) GNU ld and ld.lld export a protected-visibility definition: it
/// goes in `.dynsym` as `GLOBAL PROTECTED`, and `dlsym` finds it. Protected
/// data behaves the same.
#[test]
fn replace_exports_a_new_protected_definition() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let main = "#include <stdio.h>\n#include <dlfcn.h>\nint f(int);\n\
                int main(void) { void *h = dlopen(0, RTLD_NOW); void *p = dlsym(h, \"api_new\");\n\
                printf(\"f=%d api_new %s\\n\", f(3), p ? \"found\" : \"absent\"); return 0; }\n";
    let body = |k: u32| {
        format!("{{ volatile int s = {k}; for (int i = 0; i < x; i++) s = s * 3 + i * {k} ^ (s >> 2); return s; }}")
    };
    let before = format!("int f(int x) {}\n", body(1));
    let after = format!(
        "int f(int x) {}\n__attribute__((visibility(\"protected\"))) int api_new(int x) {}\n",
        body(2),
        body(4)
    );
    let (patched, fresh, stats) = edit_and_relink(
        "gcc",
        &["-O1", "-fPIE", "-ffunction-sections"],
        &[("main.c", main), ("api.c", &before)],
        ("api.c", &after),
        &["main.o", "api.o"],
        &["-rdynamic", "-ldl"],
    );
    assert_eq!(fresh, "f=70 api_new found\n");
    assert_eq!(patched, fresh, "the patched image does not export the new protected definition\n{stats}");
}
