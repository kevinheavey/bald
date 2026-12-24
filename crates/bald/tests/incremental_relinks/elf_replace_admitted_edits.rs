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

/// An implicit linker script (a script given as an input file, not with
/// `-T`) bounds a table its SECTIONS collect. An edit that grows one entry
/// is linked in full: the re-placing patch read only the command line's
/// options, placed the grown entry elsewhere and kept the old bounds, so
/// the program counted 2 entries for 8 (with padding). The script's
/// assignments, ASSERTs and VERSION nodes were likewise stale or skipped.
#[test]
fn replace_declines_an_implicit_script() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let run_driver = |cache: &str, args: &[&str]| {
        let output = Command::new("gcc")
            .current_dir(dir)
            .env("BALD_CACHE", cache)
            .arg(format!("-B{}", dir.display()))
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success(), "gcc {args:?}: {}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    let main = "#include <stdio.h>\nextern const int tab_start[], tab_end[];\n\
                __attribute__((section(\".mytab\"), used)) static const int m_entry = 100;\n\
                int main(void) { int n = tab_end - tab_start, s = 0;\n\
                for (int i = 0; i < n; i++) s += tab_start[i];\n\
                printf(\"entries=%d sum=%d\\n\", n, s); return 0; }\n";
    let entries = |list: &str| {
        format!(
            "__attribute__((section(\".mytab\"), used)) static const int a[] = {{{list}}};\n\
                 int unused(void) {{ return 0; }}\n"
        )
    };
    std::fs::write(dir.join("main.c"), main).unwrap();
    std::fs::write(dir.join("a.c"), entries("1")).unwrap();
    std::fs::write(dir.join("imp.ld"), "SECTIONS { .mytab : { tab_start = .; KEEP(*(.mytab)) tab_end = .; } }\n")
        .unwrap();
    run_driver("0", &["-O1", "-c", "main.c", "a.c"]);
    let grown = entries("1, 2, 3, 4");
    let edit = ("a.c", grown.as_str());
    let stats =
        crate::support::edit_and_relink(dir, run_driver, &["-O1"], edit, &["main.o", "a.o", "imp.ld"], &["-Wl,-w"]);
    let (patched, fresh) = (stdout_of(&dir.join("out")), stdout_of(&dir.join("fresh")));
    assert!(fresh.ends_with(" sum=110\n"), "{fresh}");
    assert_eq!(patched, fresh, "the re-placed table kept the implicit script's old bounds\n{stats}");
}

/// GHC puts a function's info table, and `-fsanitize=kcfi` its type hash,
/// right before the entry, and both are read through the function's address.
/// The jump a patch left at that address had `int3` before it: Haskell
/// programs crashed after an edit.
#[test]
fn replace_keeps_data_before_a_function_readable_through_its_address() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    // The addresses are in the object that is not edited, and in the one that is.
    let main = "#include <stdio.h>\nextern int f1(int), f2(int), (*table[2])(int);\nint (*kept[2])(int) = { f1, f2 };\n\
                int main(void) { for (int i = 0; i < 2; i++)\n\
                printf(\"%lx %lx %d\\n\", ((long *)table[i])[-1], ((long *)kept[i])[-1], kept[i](1)); return 0; }\n";
    for sized in [true, false] {
        let functions = |body: usize, tag: u32| {
            let mut text = String::from(
                "extern int f1(int), f2(int);\nint (*table[2])(int) = { f1, f2 };\n__asm__(\".text\\n\"\n",
            );
            for k in 1..=2 {
                let size = if sized { format!(".size f{k}, . - f{k}\\n") } else { String::new() };
                text += &format!(
                    "\".p2align 3\\n.quad {tag}{k}\\n.globl f{k}\\n.type f{k}, @function\\nf{k}:\\n\
                     .rept {body}\\nnopl 0(%rax,%rax)\\n.endr\\nleal {k}(%rdi), %eax\\nret\\n{size}\"\n"
                );
            }
            text + ");\n"
        };
        let (patched, fresh, stats) = edit_and_relink(
            "gcc",
            &["-g", "-O1"],
            &[("main.c", main), ("f.c", &functions(1, 7))],
            ("f.c", &functions(200, 8)),
            &["main.o", "f.o"],
            &[],
        );
        assert_eq!(fresh, "51 51 2\n52 52 3\n");
        assert_eq!(patched, fresh, "sized {sized}: the data before the functions is lost\n{stats}");
    }
}
