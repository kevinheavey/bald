//! What keeps a section after an edit took away the reference that kept it.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use crate::support::{checked, scratch, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

/// Only the unwind record of `passes` refers to its personality routine once `main` does not, and only that calls
/// `helper`. A patch sees that both stay, and an exception still passes. If the object of `passes` has no local symbol,
/// nothing tells whether the link kept it, and the link runs in full.
#[test]
fn what_an_unwind_record_refers_to_stays() {
    skip_unless!(available("g++"), "skipping: g++ not available");
    for (linker, file) in [("bfd", ".file \"passes.c\"\n"), ("lld", ".file \"passes.c\"\n"), ("bfd", ""), ("lld", "")] {
        let temp = scratch(&["ld.bfd", "ld.lld"]);
        let dir = temp.path();
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            let options = ["-O1", "-fPIE", "-ffunction-sections", "-fdata-sections", "-c", name];
            checked(dir, if name.ends_with(".c") { "gcc" } else { "g++" }, "0", &options);
        };
        compile(
            "passes.s",
            &format!(
                "{file}.section .text.passes,\"ax\",@progbits\n.globl passes\n.type passes,@function\npasses:\n\
                 .cfi_startproc\n.cfi_personality 0x1b,routine\nsub $8,%rsp\n.cfi_def_cfa_offset 16\ncall throws@PLT\n\
                 add $8,%rsp\n.cfi_def_cfa_offset 8\nret\n.cfi_endproc\n.section .note.GNU-stack,\"\",@progbits\n"
            ),
        );
        // (8 is `_URC_CONTINUE_UNWIND`.)
        compile("routine.c", "int helper(int);\nint routine(void) { return helper(8); }\n");
        compile("helper.c", "int helper(int x) { __asm__ volatile(\"nop\"); return x; }\n");
        compile(
            "catches.cc",
            "extern \"C\" int passes();\nvoid throws() __asm__(\"throws\");\nvoid throws() { throw 5; }\n\
             extern \"C\" int catches() { try { return passes(); } catch (int x) { return x; } }\n",
        );
        let main = |uses: &str, end: &str| {
            let (before, inside) = uses.split_once('|').unwrap_or_default();
            format!(
                "#include <stdio.h>\nint catches(void), routine(void), helper(int);\n{before}\n\
                 int main(void) {{ {inside} printf(\"%d{end}\\n\", catches()); return 0; }}\n"
            )
        };
        let uses = "int (*volatile p)(void) = routine;|if (!p) helper(3);";
        let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
        let linker = format!("-fuse-ld={linker}");
        let link = |out: &str, cache: &str, more: &str| {
            let inputs = ["main.o", "catches.o", "passes.o", "routine.o", "helper.o", "-o", out, more];
            checked(dir, "g++", cache, &[&[path.as_str(), &linker, "-pie"], &inputs[..]].concat())
        };
        for (at, (uses, end)) in [(uses, ""), (uses, "."), ("", "."), ("", "..")].into_iter().enumerate() {
            compile("main.c", &main(uses, end));
            let stats = link("prog", cache.to_str().unwrap(), "-Wl,--gc-sections,--no-fork,--incremental,--stats");
            link("fresh", "0", "-Wl,--gc-sections,--no-fork");
            assert_eq!(stdout_of(&dir.join("fresh")), format!("5{end}\n"));
            assert_eq!(stdout_of(&dir.join("prog")), format!("5{end}\n"), "{at} with {linker}\n{stats}");
            let patched = at != 0 && (at != 2 || !file.is_empty());
            assert_eq!(stats.contains("replace-link"), patched, "{at} with {linker} {file}\n{stats}");
        }
    }
}

/// `main` was what kept `first`, and `second`, which `also` calls, is in the same section group. A full link keeps the
/// sections of a group together, so that the image still imports what only `first` calls.
#[test]
fn a_section_stays_with_the_others_of_its_group() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    for linker in ["bfd", "lld"] {
        let temp = scratch(&["ld.bfd", "ld.lld"]);
        let dir = temp.path();
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-fdata-sections", "-c", name]);
        };
        let function = |name: &str, body: &str| {
            format!(
                ".section .text.{name},\"axG\",@progbits,both,comdat\n.globl {name}\n.type {name},@function\n\
                 {name}: {body}\n"
            )
        };
        let note = ".section .note.GNU-stack,\"\",@progbits\n";
        let text = [&function("first", "jmp strverscmp@PLT"), &function("second", "mov $4,%eax\nret"), note].concat();
        compile("group.s", &format!(".file \"group.c\"\n{text}"));
        compile("calls.c", "int first(const char *, const char *);\nint calls(void) { return first(\"1\", \"2\"); }\n");
        compile("also.c", "int second(void);\nint also(void) { return second(); }\n");
        let main = |uses: &str, end: &str| {
            format!(
                "#define _GNU_SOURCE\n#include <stdio.h>\n#include <string.h>\nint also(void), calls(void);\n\
                 int main(int count, char **words) {{\n{uses}\nprintf(\"%d{end}\\n\", also()); return 0; }}\n"
            )
        };
        let uses = "if (count > 5) printf(\"%d %d\", strverscmp(words[0], words[1]), calls());";
        let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
        let linker = format!("-fuse-ld={linker}");
        let link = |out: &str, cache: &str, more: &str| {
            let inputs = ["main.o", "calls.o", "also.o", "group.o", "-o", out, more];
            checked(dir, "gcc", cache, &[&[path.as_str(), &linker, "-pie"], &inputs[..]].concat())
        };
        for (at, (uses, end)) in [(uses, ""), (uses, "."), ("", "."), ("", "..")].into_iter().enumerate() {
            compile("main.c", &main(uses, end));
            let stats = link("prog", cache.to_str().unwrap(), "-Wl,--gc-sections,--no-fork,--incremental,--stats");
            link("fresh", "0", "-Wl,--gc-sections,--no-fork");
            for out in ["prog", "fresh"] {
                assert_eq!(stdout_of(&dir.join(out)), format!("4{end}\n"), "{at} with {linker}\n{stats}");
                let names = Command::new("nm").current_dir(dir).args(["-D", out]).output().unwrap();
                let names = String::from_utf8(names.stdout).unwrap();
                assert!(names.contains("strverscmp"), "{out} {at} with {linker}\n{stats}\n{names}");
            }
            assert_eq!(stats.contains("replace-link"), at != 0, "{at} with {linker}\n{stats}");
        }
    }
}

/// Without unwind records, nothing that a loader reads tells a function that no one uses.
const NO_UNWIND: &[&str] = &["-fno-asynchronous-unwind-tables"];

/// Links `main.c` with the objects of `files` after each of `edits`, an edit being the new text of some files, and
/// compares what the program prints and imports with what a full link's does. Returns the reports of the links.
fn histories(of: (&str, &[&str]), options: &[&str], order: &[&str], edits: &[&[(&str, &str)]]) -> Vec<String> {
    compared(true, of, options, order, edits)
}

/// The same, where `imports` says whether to compare those.
fn compared(
    imports: bool,
    (linker, unwind): (&str, &[&str]),
    options: &[&str],
    order: &[&str],
    edits: &[&[(&str, &str)]],
) -> Vec<String> {
    let temp = scratch(&["ld.bfd", "ld.lld"]);
    let dir = temp.path();
    let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
    let linker = format!("-fuse-ld={linker}");
    let link = |out: &str, cache: &str, more: &[&str]| {
        let fixed = [path.as_str(), &linker, "-pie", "-Wl,--no-fork", "-o", out];
        checked(dir, "gcc", cache, &[&fixed[..], order, options, more].concat())
    };
    let step = |edit: &&[(&str, &str)]| {
        for (name, text) in *edit {
            std::fs::write(
                dir.join(name),
                format!("#define _GNU_SOURCE\n#include <stdio.h>\n#include <string.h>\n{text}"),
            )
            .unwrap();
            let compile = ["-O1", "-w", "-fPIE", "-fno-builtin", "-ffunction-sections", "-fdata-sections", "-c", name];
            let (compiler, more) = if name.ends_with(".cc") { ("g++", &[][..]) } else { ("gcc", unwind) };
            checked(dir, compiler, "0", &[&compile[..], more].concat());
        }
        let stats = link("prog", cache.to_str().unwrap(), &["-Wl,--incremental,--stats"]);
        link("fresh", "0", &[]);
        let told = |program: &str| {
            let symbols =
                Command::new("readelf").args(["-W", "--dyn-syms", program]).current_dir(dir).output().unwrap();
            let symbols = String::from_utf8(symbols.stdout).unwrap();
            let names = symbols.lines().filter_map(|line| line.split(" UND ").nth(1)?.split_whitespace().next());
            let mut names: Vec<String> = names.map(str::to_owned).collect();
            names.sort_unstable();
            assert!(!names.is_empty());
            (stdout_of(&dir.join(program)), if imports { names } else { Vec::new() })
        };
        assert_eq!(told("prog"), told("fresh"), "{linker} {options:?} {order:?}\n{stats}");
        stats
    };
    edits.iter().map(step).collect()
}

const COMPARES: &str = "(void) { return strverscmp(\"a\", \"a\") + 5; }\n";
/// `main` of the tests below, with its own use of `strverscmp` and with `calls` or without.
fn main_text(uses: bool) -> String {
    let uses = if uses { "if (count > 5) printf(\"%d %d\", strverscmp(words[0], words[1]), calls());" } else { "" };
    format!(
        "int calls(void), also(void);\nint main(int count, char **words) {{ {uses} printf(\"%d\\n\", also()); return 0; }}\n"
    )
}

/// The link folded `kept` into `goes`, or the other way round, and an edit takes the last use of `goes`. The code there
/// is still that of `kept`, so that what it calls stays bound.
#[test]
fn a_function_folded_into_an_unused_one_keeps_its_imports() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    for linker in ["bfd", "lld"] {
        for weak in ["", "__attribute__((weak)) "] {
            for (first, second) in [("kept.o", "goes.o"), ("goes.o", "kept.o")] {
                let (kept, goes) = (format!("{weak}int kept{COMPARES}"), format!("{weak}int goes{COMPARES}"));
                let start = [
                    ("main.c", &main_text(true)[..]),
                    ("calls.c", "int kept(void), goes(void);\nint calls(void) { return kept() * goes(); }\n"),
                    ("also.c", "int kept(void);\nint also(void) { return kept(); }\n"),
                    ("kept.c", &kept),
                    ("goes.c", &goes),
                ];
                let order = ["main.o", "calls.o", "also.o", first, second];
                let edits: &[&[_]] = &[&start, &[("main.c", &main_text(false))]];
                let stats = histories((linker, &[]), &["-Wl,--gc-sections,--icf=all"], &order, edits);
                assert!(stats[1].contains("replace-link") || stats[1].contains("re-place declined"), "{}", stats[1]);
            }
        }
    }
}

/// A patch adds a weak function that the link had dropped. When `main` stops using what that one calls, the search has
/// to know the function by its new place.
#[test]
fn a_weak_function_that_a_patch_added_keeps_its_imports() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    for linker in ["bfd", "lld"] {
        let start = [
            ("main.c", &main_text(true)[..]),
            ("calls.c", "int calls(void) { return 1; }\n"),
            ("also.c", "int also(void) { return 2; }\n"),
            ("added.c", &format!("__attribute__((weak)) int added{COMPARES}")),
        ];
        let order = ["main.o", "calls.o", "also.o", "added.o"];
        let uses = ("also.c", "int added(void);\nint also(void) { return added(); }\n");
        let stats = histories(
            (linker, &[]),
            &["-Wl,--gc-sections"],
            &order,
            &[&start, &[uses], &[("main.c", &main_text(false))]],
        );
        for stats in &stats[1..] {
            assert!(stats.contains("replace-link"), "{linker}\n{stats}");
        }
    }
}

/// The link folds `first` into `second`, or the other way round, since `one` and `two` are the same. When `one` changes,
/// the call in the shared bytes would be right for one of them only.
#[test]
fn functions_that_differ_after_an_edit_do_not_stay_folded() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let returns = |name: &str, value: i32| format!("int {name}(void) {{ return {value}; }}\n");
    let calls =
        |name: &str, callee: &str| format!("int {callee}(void);\nint {name}(void) {{ return {callee}() + 1; }}\n");
    for linker in ["bfd", "lld"] {
        for objects in [["first.o", "second.o"], ["second.o", "first.o"]] {
            let start = [
                (
                    "main.c",
                    "int first(void), second(void);\n\
                     int main(void) { printf(\"%d %d\\n\", first(), second()); return 0; }\n",
                ),
                ("first.c", &calls("first", "one")[..]),
                ("second.c", &calls("second", "two")),
                ("one.c", &returns("one", 3)),
                ("two.c", &returns("two", 3)),
            ];
            for changed in ["one", "two"] {
                let file = format!("{changed}.c");
                let edits: [&[_]; 3] = [&start, &[(&file, &returns(changed, 4))], &[(&file, &returns(changed, 5))]];
                histories(
                    (linker, &[]),
                    &["-Wl,--gc-sections,--icf=all"],
                    &["main.o", objects[0], objects[1], "one.o", "two.o"],
                    &edits,
                );
            }
        }
    }
}

/// The link folded `calls` into `also`. A patch lays the changed `calls` out on its own, the next one drops it, and the
/// third needs it again: by then the record of the folds says nothing of it any more.
#[test]
fn a_function_that_is_no_longer_folded_is_not_found_there() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    for linker in ["bfd", "lld"] {
        for order in [["calls.o", "also.o"], ["also.o", "calls.o"]] {
            let main = |uses: &str| {
                format!("int calls(void), also(void);\nint main(void) {{ printf(\"%d\\n\", {uses}); return 0; }}\n")
            };
            let both = main("calls() * 10 + also()");
            let start = [
                ("main.c", &both[..]),
                ("calls.c", "int calls(void) { return 2; }\n"),
                ("also.c", "int also(void) { return 2; }\n"),
            ];
            let (changed, without) = (("calls.c", "int calls(void) { return 3; }\n"), main("also()"));
            let edits: [&[_]; 4] = [&start, &[changed], &[("main.c", &without)], &[("main.c", &both)]];
            histories((linker, &[]), &["-Wl,--gc-sections,--icf=all"], &["main.o", order[0], order[1]], &edits);
        }
    }
}

/// Nothing uses `other` for a while, and an edit takes away the last other use of an import that it needs. A patch
/// must not leave `other` without it, since a later edit uses `other` again.
#[test]
fn a_function_that_comes_back_has_its_imports() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let main = |calls: &str| {
        format!("int calls(void), other(void);\nint main(void) {{ printf(\"%d\\n\", {calls}); return 0; }}\n")
    };
    let (both, one) = (main("calls() * 100 + other()"), main("calls()"));
    let start = [
        ("main.c", &both[..]),
        ("calls.c", "int calls(void) { return strverscmp(\"a\", \"a\") + 2; }\n"),
        ("other.c", &format!("int other{COMPARES}")),
    ];
    let without = [("calls.c", "int calls(void) { return 3; }\n")];
    let edits: [&[_]; 4] = [&start, &[("main.c", &one)], &without, &[("main.c", &both)]];
    for linker in ["bfd", "lld"] {
        for unwind in [NO_UNWIND, &[]] {
            let order = ["main.o", "calls.o", "other.o"];
            let stats = histories((linker, unwind), &["-Wl,--gc-sections"], &order, &edits);
            assert!(stats[1].contains("replace-link"), "{linker} {unwind:?}\n{}", stats[1]);
        }
        // An object laid out again keeps what is in a section with an identifier for a name, and so its import.
        let other = format!("__attribute__((section(\"named\"))) int other{COMPARES}");
        let start = [start[0], start[1], ("other.c", &other)];
        let edits = [&start[..], edits[1], edits[2], edits[3]];
        compared(false, (linker, &[]), &["-Wl,--gc-sections"], &["main.o", "calls.o", "other.o"], &edits);
    }
}

/// `first`, `second` and `last` have equal copies of `shared`. The program has that of `last`, which `first` stands
/// before. An edit of `last` gives `ahead` another copy of `moves`, so that `second`, which had that one, is laid out
/// again in a later round and would get `shared` too. Later `second` has another `shared`, but that of `first` counts.
#[test]
fn the_first_copy_counts_after_its_holder_changed_with_another() {
    skip_unless!(available("g++"), "skipping: g++ not available");
    let file = |name: &str, copies: &[(&str, i32)], own: i32| {
        let inline = |(copy, value): &(&str, i32)| {
            format!("inline __attribute__((noinline)) int {copy}() {{ return {value}; }}\n")
        };
        let calls: String = copies.iter().map(|(copy, _)| format!(" + {copy}()")).collect();
        copies.iter().map(inline).collect::<String>() + &format!("int {name}() {{ return {own}{calls}; }}\n")
    };
    let main = "int ahead(), first(), second(), last();\n\
                int main() { printf(\"%d %d %d %d\\n\", ahead(), first(), second(), last()); return 0; }\n";
    let start = [
        ("main.cc", main),
        ("ahead.cc", &file("ahead", &[], 10)[..]),
        ("first.cc", &file("first", &[], 20)),
        ("second.cc", &file("second", &[("moves", 5)], 30)),
        ("last.cc", &file("last", &[("shared", 2)], 40)),
    ];
    let first = [("first.cc", &file("first", &[("shared", 2)], 20)[..])];
    let second = [("second.cc", &file("second", &[("moves", 5), ("shared", 2)], 30)[..])];
    let both =
        [("ahead.cc", &file("ahead", &[("moves", 7)], 10)[..]), ("last.cc", &file("last", &[("shared", 2)], 41))];
    let other = [("second.cc", &file("second", &[("moves", 5), ("shared", 1)], 30)[..])];
    for linker in ["bfd", "lld"] {
        let order = ["main.o", "ahead.o", "first.o", "second.o", "last.o"];
        histories((linker, &[]), &[], &order, &[&start, &first, &second, &both, &other]);
    }
}

/// `u` has a weak `f` that loses to another file's, and calls that code by a local name. So the link keeps the code, but
/// `f` means the other one, also once a patch laid `u` out, `--icf` folded the code or the link collected the other one.
#[test]
fn a_definition_that_loses_stays_for_a_local_name() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    const DECLARED: &str = "#include <ctype.h>\n#include <stdlib.h>\nint f(int), g(int), h(int), a(void);\n";
    let main = |shown: &str| {
        format!("{DECLARED}int main(int count, char **words) {{ printf(\"%d\\n\", {shown}); return 0; }}\n")
    };
    let user = |body: &str, shown: &str| {
        format!(
            "{DECLARED}__attribute__((weak, noinline)) int f(int x) {{ return {body}; }}\n\
             static int local(int) __attribute__((alias(\"f\")));\nint a(void) {{ return {shown}; }}\n"
        )
    };
    const PLAIN: (&str, &str) = ("u.c", "int a(void) { return 1; }\n");
    const FORTY: (&str, &str) = ("f.c", "int f(int x) { return x + 40; }\n");
    let check = |icf: &str, order: &[&str], edits: &[&[(&str, &str)]], full: &[usize]| {
        for linker in ["bfd", "lld"] {
            let stats = histories((linker, &[]), &["-Wl,--gc-sections", icf], order, edits);
            for (at, stats) in stats.iter().enumerate() {
                assert_eq!(stats.contains("replace-link"), !full.contains(&at), "{at} with {linker}\n{stats}");
            }
        }
    };
    let (short, once, more) = (main("a()"), main("a() + 1"), main("a() + f(1)"));

    // What only that code of an object that was laid out calls is used.
    let start = [
        ("main.c", &main("a() + f(1) + h(2)")[..]),
        FORTY,
        ("h.c", &format!("{DECLARED}int h(int x) {{ return abs(x) + 1; }}\n")),
        PLAIN,
    ];
    let calls = user("h(x) + 7", "local(3)");
    let order = ["main.o", "f.o", "h.o", "u.o"];
    check("-Wl,--icf=none", &order, &[&start, &[("u.c", &calls)], &[("main.c", &more)]], &[0]);

    // That code was folded into the equal `g`.
    let start = [
        ("main.c", &short[..]),
        FORTY,
        ("g.c", &format!("{DECLARED}int g(int x) {{ return toupper(x) * 3; }}\n")),
        ("u.c", &user("toupper(x) * 3", "local(3) + g(4)")),
    ];
    let order = ["main.o", "f.o", "g.o", "u.o"];
    check("-Wl,--icf=all", &order, &[&start, &[("main.c", &once)], &[("main.c", &more)]], &[0]);

    // The `f` in use goes, with its import.
    let start = [
        ("main.c", &more[..]),
        ("u.c", &user("x * 3", "local(3)")),
        ("f.c", "int f(int x) { return strcoll(\"a\", \"a\") + 40; }\n"),
    ];
    check("-Wl,--icf=none", &["main.o", "u.o", "f.o"], &[&start, &[("main.c", &short)]], &[0]);

    // The code of another file with such a copy goes. The `f` in use goes with it, for itself and not as that copy.
    let start = [
        ("f.c", &format!("{DECLARED}int f(int x) {{ return x + 40 + h(x); }}\n")[..]),
        ("u.c", &user("x * 3", "local(3)")),
        ("h.c", "int h(int x) { return strcoll(\"a\", \"a\") + 1; }\n"),
        ("t.c", &user("x * 5", "local(3) + f(4)").replace("a(void)", "t(void)")),
        ("main.c", &main("t()").replace("a(void)", "t(void)")),
    ];
    check("-Wl,--icf=none", &["f.o", "u.o", "h.o", "t.o", "main.o"], &[&start, &[("main.c", &short)]], &[0]);

    // `u` comes back after an edit, while the link had collected the other `f`.
    let start = [("main.c", &short[..]), PLAIN, FORTY];
    let (seven, none) = (user("7", "local(3)"), main("5"));
    let edits = [&start[..], &[("u.c", &seven)], &[("main.c", &none)], &[("main.c", &short)], &[("main.c", &more)]];
    check("-Wl,--icf=none", &["main.o", "u.o", "f.o"], &edits, &[0, 2, 3]);
}

/// The full link noted a root by its index in the first `b.o`, where the edited one has `b`. Once `main` does not call
/// that, its import goes.
#[test]
fn sections_that_an_edit_renumbered_are_not_those_on_record() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let main = |shown: &str| format!("int b(void);\nint main(void) {{ printf(\"%d\\n\", {shown}); return 0; }}\n");
    let (start, edited, last) = (main("b() + 2"), main("b()"), main("5"));
    let start = [("main.c", &start[..]), ("b.c", "int b(void) { return 1; }\n")];
    const COMPARES: &str = "int z(void) { return strcoll(\"a\", \"a\"); }\n\
                            int b(void) { return strcoll(\"a\", \"a\") + 4; }\n";
    let edits = [&start[..], &[("b.c", COMPARES)], &[("main.c", &edited)], &[("main.c", &last)]];
    for linker in ["bfd", "lld"] {
        let order = ["main.o", "b.o"];
        let stats = histories((linker, &[]), &["-Wl,--gc-sections"], &order, &edits);
        assert!(stats[3].contains("replace-link"), "{linker}\n{}", stats[3]);
    }
}
