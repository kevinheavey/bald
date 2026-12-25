#![cfg(target_os = "linux")]
use crate::support::{checked, scratch, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::path::Path;

fn link(dir: &Path, linker: Option<&Path>, cache: &str, objects: &[&str], extra: &[&str], out: &str) -> String {
    let ld_path = format!("--ld-path={}", linker.map_or_else(|| dir.join("ld.lld"), Path::to_path_buf).display());
    let mut args = vec!["-fuse-ld=lld", ld_path.as_str()];
    args.extend(objects);
    args.extend(extra);
    args.extend(["-o", out]);
    checked(dir, "clang", cache, &args)
}

/// Under `--icf=safe` LLD folds only sections none of whose symbols clang's
/// `.llvm_addrsig` table marks address-significant, so two functions whose
/// addresses a program takes keep distinct addresses (C requires `f != g`).
#[test]
fn lld_icf_safe_patch_unfolds_functions_an_edit_makes_address_significant() {
    skip_unless!(available("clang"), "skipping: clang not available");
    let temp = scratch(&["ld.lld"]);
    let dir = temp.path();
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "main.c",
        "#include <stdio.h>\nint f(int), g(int); int c_func(void);\n\
         int main(void) { printf(\"%d %d %d\\n\", f(1), g(2), c_func()); return 0; }\n",
    );
    write("u.c", "int f(int x) { return x * 7 + 3; }\n");
    write("v.c", "int g(int x) { return x * 7 + 3; }\n");
    write("c.c", "int c_func(void) { return 5; }\n");
    let compile = |files: &[&str]| {
        let mut args = vec!["-O1", "-fPIE", "-ffunction-sections", "-c"];
        args.extend(files);
        checked(dir, "clang", "0", &args);
    };
    compile(&["main.c", "u.c", "v.c", "c.c"]);
    let objects = ["main.o", "u.o", "v.o", "c.o"];
    link(dir, None, cache, &objects, &["-Wl,--icf=safe", "-Wl,--incremental,--no-fork"], "prog");
    assert_eq!(stdout_of(&dir.join("prog")), "10 17 5\n");
    write(
        "c.c",
        "int f(int), g(int);\nint (*volatile pf)(int) = f;\nint (*volatile pg)(int) = g;\n\
         int c_func(void) { return pf == pg; }\n",
    );
    compile(&["c.c"]);
    let stats = link(dir, None, cache, &objects, &["-Wl,--icf=safe", "-Wl,--incremental,--no-fork,--stats"], "prog");
    link(dir, Some(&reference_lld_path(Flavor::LdLld)), "0", &objects, &["-Wl,--icf=safe"], "reference");
    assert_eq!(stdout_of(&dir.join("reference")), "10 17 0\n", "the reference LLD");
    link(dir, None, "0", &objects, &["-Wl,--icf=safe", "-Wl,--no-fork"], "fresh");
    assert_eq!(stdout_of(&dir.join("fresh")), "10 17 0\n", "the fresh link");
    assert_eq!(
        stdout_of(&dir.join("prog")),
        "10 17 0\n",
        "the patched program keeps f folded into g though both are now address-significant\n{stats}"
    );
}

/// An object between `--start-lib` and `--end-lib` is loaded, as an archive
/// member is, only when a strong reference asks for a name it defines; a weak
/// reference does not load it and resolves to zero.
#[test]
fn lld_patch_unbinds_a_weak_reference_when_a_lazy_object_is_no_longer_loaded() {
    skip_unless!(available("gcc") && available("clang"), "skipping: gcc or clang not available");
    let temp = scratch(&["ld.lld"]);
    let dir = temp.path();
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "main.c",
        "#include <stdio.h>\nint c_func(int); int f3(int) __attribute__((weak));\n\
         int main(void) { printf(\"%d %s\\n\", c_func(1), f3 ? \"f3 present\" : \"f3 absent\"); return 0; }\n",
    );
    write("lazy.c", "int f3(int x) { return x + 3; }\n");
    write("c.c", "int f3(int);\nint c_func(int x) { return f3(x); }\n");
    checked(dir, "gcc", "0", &["-O1", "-fPIE", "-c", "main.c", "lazy.c", "c.c"]);
    let objects = ["main.o", "c.o", "-Wl,--start-lib", "lazy.o", "-Wl,--end-lib"];
    link(dir, None, cache, &objects, &["-Wl,--incremental,--no-fork"], "prog");
    assert_eq!(stdout_of(&dir.join("prog")), "4 f3 present\n");
    write(
        "c.c",
        "int c_func(int x) { volatile int s = 0;\nfor (int i = 0; i < x; i++) s += i * 3;\n\
         return 7 + s * 0; }\n",
    );
    checked(dir, "gcc", "0", &["-O1", "-fPIE", "-c", "c.c"]);
    let stats = link(dir, None, cache, &objects, &["-Wl,--incremental,--no-fork,--stats"], "prog");
    link(dir, Some(&reference_lld_path(Flavor::LdLld)), "0", &objects, &[], "reference");
    assert_eq!(stdout_of(&dir.join("reference")), "7 f3 absent\n", "the reference LLD");
    link(dir, None, "0", &objects, &["-Wl,--no-fork"], "fresh");
    assert_eq!(stdout_of(&dir.join("fresh")), "7 f3 absent\n", "the fresh link");
    assert_eq!(
        stdout_of(&dir.join("prog")),
        "7 f3 absent\n",
        "the patched program keeps the lazy object a full link no longer loads\n{stats}"
    );
}

/// A function is folded into a like one of an object that a patch then lays out again. The next edit moves another
/// function, whose address the folded code takes. A pointer to it there and one in a table have to stay equal.
#[test]
fn a_function_that_another_was_folded_into_follows_a_moved_one() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let taken = "int moved(int);\nextern int (*const volatile table[])(int);\n";
    let like =
        |name: &str| format!("int {name}(int x) {{ int (*volatile p)(int) = moved; return (p == table[0]) + x; }}\n");
    let main = "#include <stdio.h>\nint grow(void) { return 1; }\nint first(int), second(int), extra(void), moved(int);\n\
        int main(void) { printf(\"%d %d %d %d\\n\", first(0), second(0), extra(), moved(1)); return 0; }\n";
    let edited = |extra: &str| format!("{taken}{}int extra(void) {{ return {extra}; }}\n", like("first"));
    let moved = |more: &str| {
        format!("int grow(void);\nint moved(int x) {{ if (x > 100) x += grow(); {more} return x + 1; }}\n")
    };
    let (longer, grown) = ("moved(5) * moved(3) + moved(7) * 3", "x += grow(); x *= grow(); x -= grow();".repeat(6));
    for linker in ["-fuse-ld=bfd", "-O1"] {
        for (position, output) in [("-fno-pie", "-no-pie"), ("-fPIE", "-pie")] {
            let temp = scratch(&["ld", "ld.bfd"]);
            let dir = temp.path();
            let compile = |name: &str, text: &str| {
                std::fs::write(dir.join(name), text).unwrap();
                checked(dir, "gcc", "0", &["-O1", position, "-ffunction-sections", "-fdata-sections", "-c", name]);
            };
            compile("main.c", main);
            compile("twin.c", &format!("{taken}{}", like("second")));
            compile("table.c", "int moved(int);\nint (*const volatile table[])(int) = { moved };\n");
            let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
            let link = |out: &str, cache: &str, extra: &str| {
                let inputs = ["main.o", "edited.o", "twin.o", "table.o", "moved.o", "-o", out, extra];
                checked(dir, "gcc", cache, &[&[&path, linker, output, "-Wl,--icf=all"][..], &inputs].concat())
            };
            for (extra, more, printed) in
                [("1", "", "1 1 1 2\n"), (longer, "", "1 1 48 2\n"), (longer, &*grown, "1 1 48 2\n")]
            {
                compile("edited.c", &edited(extra));
                compile("moved.c", &moved(more));
                let stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
                link("fresh", "0", "-Wl,--no-fork");
                assert_eq!(stdout_of(&dir.join("fresh")), printed, "the fresh link");
                assert_eq!(stdout_of(&dir.join("prog")), printed, "{linker} {output}\n{stats}");
            }
        }
    }
}

/// An unchanged object that a patch lays out again, for a copy of an inline
/// function that goes to another, may hold code others were folded into. That
/// stays, and so does its unwind record: a second one would be a duplicate in
/// `.eh_frame_hdr`, which GNU ld's mode refuses to write.
#[test]
fn a_patch_keeps_one_unwind_record_for_code_others_were_folded_into() {
    skip_unless!(available("clang"), "skipping: clang not available");
    for linker in ["ld.lld", "ld.bfd"] {
        let temp = scratch(&[linker]);
        let dir = temp.path();
        let (cache, path) = (dir.join("cache"), dir.join(linker));
        let cache = cache.to_str().unwrap();
        let shared = |step: &str| {
            format!(
                "template<int K> struct T {{ __attribute__((noinline)) static long f(long x) {{ return {step} + K; }} }};\n"
            )
        };
        let twin = |name: &str| format!("__attribute__((noinline)) long {name}(long x) {{ return x * x * 5 + 11; }}\n");
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            checked(dir, "clang++", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
        };
        compile(
            "main.cc",
            "#include <stdio.h>\nlong a(long), b(long), c(long);\n\
             int main() { printf(\"%ld %ld %ld\\n\", a(3), b(4), c(5)); }\n",
        );
        compile("a.cc", &format!("{}{}long a(long x) {{ return ta(x) + T<1>::f(x); }}\n", shared("x * 7"), twin("ta")));
        compile("b.cc", &format!("{}long b(long x) {{ return tb(x) + 1; }}\n", twin("tb")));
        compile("c.cc", "long c(long x) { return x; }\n");
        let link = |cache: &str, out: &str| {
            let ld_path = format!("--ld-path={}", path.display());
            let objects = ["main.o", "c.o", "a.o", "b.o"];
            let options = ["-pie", "-Wl,--icf=all", "-Wl,--incremental,--no-fork,--stats", "-o", out];
            let mut args = vec![ld_path.as_str()];
            args.extend(objects.iter().chain(&options));
            checked(dir, "clang++", cache, &args)
        };
        link(cache, "prog");
        assert_eq!(stdout_of(&dir.join("prog")), "78 92 5\n");
        // `c.o` comes first with a copy of its own now.
        compile("c.cc", &format!("{}long c(long x) {{ return T<1>::f(x); }}\n", shared("x * 9 * x * x")));
        let stats = link(cache, "prog");
        assert!(stats.contains("replace-link:"), "{linker}: {stats}");
        assert_eq!(stdout_of(&dir.join("prog")), "300 92 1126\n", "{linker}: {stats}");
        let bytes = std::fs::read(dir.join("prog")).unwrap();
        let elf = bald_elf64_view::Elf64View::parse(&bytes).unwrap();
        let header = elf.sections().find(|&section| elf.section_name_eq(section, b".eh_frame_hdr")).unwrap();
        let rows = bytes[header.file_range(bytes.len()).unwrap()][12..].as_chunks::<8>().0;
        let starts: Vec<&[u8]> = rows.iter().map(|row| &row[..4]).collect();
        assert!(starts.windows(2).all(|pair| pair[0] != pair[1]), "{linker}: two unwind records for one function");
    }
}
