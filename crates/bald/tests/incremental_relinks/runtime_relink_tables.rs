//! Edits of programs with a section that has a table's name: an identifier,
//! which a program can find between `__start_` and `__stop_`. Each relinked
//! program must print what a cold link of the same objects does.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use crate::support::bald_bin;
use bald_test_support_drivers::CheckedCommand;
use std::path::Path;
use std::process::Command;

fn compile(dir: &Path, name: &str, source: &str, flags: &[&str]) {
    let source_file = dir.join(format!("{name}.c"));
    std::fs::write(&source_file, source).unwrap();
    let object = dir.join(format!("{name}.o"));
    let _ = std::fs::remove_file(&object);
    Command::new("gcc")
        .args(["-O1", "-fPIE", "-ffunction-sections", "-fdata-sections"])
        .args(flags)
        .arg("-c")
        .arg(&source_file)
        .arg("-o")
        .arg(&object)
        .checked_output();
}

fn link(dir: &Path, objects: &[&str], flags: &[&str], out: &str, cache: bool) -> String {
    let mut command = Command::new("gcc");
    command.current_dir(dir).arg("-B").arg(bald_bin(dir)).args(["-pie", "-Wl,--gc-sections"]);
    command.args(objects.iter().map(|name| format!("{name}.o"))).args(flags).args(["-o", out]);
    command.args(["-Wl,--incremental", "-Wl,--no-fork", "-Wl,--stats"]);
    if !cache {
        command.env("BALD_CACHE", "0");
    }
    let output = command.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "link: {log}");
    log
}

fn run(dir: &Path, program: &str) -> (Option<i32>, String) {
    let output = Command::new(dir.join(program)).env("LD_LIBRARY_PATH", dir).output().unwrap();
    (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Links `sources`, then after each of `edits` (an object and its new
/// source) relinks over the output. Every program must print what a cold
/// link's does; returns each relink's log and what its program printed.
fn edited(sources: &[(&str, &str)], flags: &[&str], edits: &[(&str, &str)]) -> Vec<(bool, String, String)> {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let shared = "int bounds(void);\n__attribute__((weak)) extern char __start_hooks[];\nint bounds(void) { return __start_hooks != 0; }\n";
    std::fs::write(dir.join("shared.c"), shared).unwrap();
    let library = ["-shared", "-fPIC", "shared.c", "-o", "libbounds.so"];
    Command::new("gcc").current_dir(dir).args(library).checked_output();
    for (name, source) in sources {
        compile(dir, name, source, &[]);
    }
    let objects: Vec<&str> = sources.iter().map(|(name, _)| *name).collect();
    link(dir, &objects, flags, "out", true);
    link(dir, &objects, flags, "out", true);
    let mut results = Vec::new();
    for (name, source) in edits {
        compile(dir, name, source, &[]);
        let log = link(dir, &objects, flags, "out", true);
        link(dir, &objects, flags, "cold", false);
        let (relinked, cold) = (run(dir, "out"), run(dir, "cold"));
        assert_eq!(cold.0, Some(0), "the cold link's program fails: {cold:?}");
        assert_eq!(relinked, cold, "the relinked program differs from the cold link's; relink log:\n{log}");
        results.push((log.contains("replace-link") || log.contains("patch-link"), log, cold.1));
    }
    results
}

/// `main` prints what `use` gives, after `body`; long enough to need more
/// room than the function had.
fn main_with(declarations: &str, value: &str, long: bool) -> String {
    let body = if long { "x += x % 3; ".repeat(200) } else { String::new() };
    format!(
        "#include <stdio.h>\n{declarations}\nint main(void) {{ volatile int x = 41; {body}printf(\"%d %d\\n\", x > 0, (int)({value})); return 0; }}\n"
    )
}

const HOOKS: &str = "__attribute__((section(\"hooks\"), noinline)) int hook(void) { return 5; }\n\
                     __attribute__((section(\"hooks\"), noinline)) int other(void) { return 6; }\n";
const CALLS: &str = "int hook(void); int other(void);";

/// Abseil's `malloc_hook`: functions in a section with a table's name, whose
/// bounds nothing names. An edit of what calls them is patched.
#[test]
fn an_edit_that_keeps_code_in_a_section_no_one_walks_is_patched() {
    let before = main_with(CALLS, "hook()", false);
    let edits = [main_with(CALLS, "hook() + 1", true), main_with(CALLS, "hook() + 2", false)];
    let results = edited(&[("main", &before), ("hooks", HOOKS)], &[], &[("main", &edits[0]), ("main", &edits[1])]);
    assert_eq!((results[0].2.as_str(), results[1].2.as_str()), ("1 6\n", "1 7\n"));
    assert!(results[0].0, "expected a patch:\n{}", results[0].1);
}

/// The edit takes the last use of a member away, and the next brings it back.
#[test]
fn an_edit_may_drop_and_restore_the_last_use_of_such_code() {
    let before = main_with(CALLS, "hook() + other()", false);
    let edits = [
        main_with(CALLS, "hook()", true),
        main_with(CALLS, "7", true),
        main_with(CALLS, "other()", true),
        main_with(CALLS, "hook() + other()", false),
    ];
    let edits: Vec<_> = edits.iter().map(|edit| ("main", edit.as_str())).collect();
    let results = edited(&[("main", &before), ("hooks", HOOKS)], &[], &edits);
    let printed: Vec<_> = results.iter().map(|(_, _, printed)| printed.as_str()).collect();
    assert_eq!(printed, ["1 5\n", "1 7\n", "1 6\n", "1 11\n"]);
}

/// An edit that starts to walk the section needs a full link, however it
/// names the bounds.
#[test]
fn an_edit_that_names_the_bounds_links_in_full() {
    let before = main_with(CALLS, "hook()", false);
    let weak_hidden = "__attribute__((weak, visibility(\"hidden\"))) extern char";
    let hidden = "__attribute__((visibility(\"hidden\"))) extern char";
    let bounds = "__start_hooks[], __stop_hooks[];";
    let length = "__stop_hooks - __start_hooks";
    for (declaration, value) in [
        (format!("extern char {bounds}"), length),
        (format!("__attribute__((weak)) extern char {bounds}"), length),
        (format!("{hidden} {bounds}"), length),
        (format!("{weak_hidden} {bounds}"), length),
        (format!("{weak_hidden} __start_hooks[];"), "__start_hooks != 0"),
        (format!("{weak_hidden} size[] __asm__(\".sizeof.hooks\");"), "(long)size"),
    ] {
        let names = format!("{CALLS} {declaration}");
        let edit = main_with(&names, &format!("hook() * 1000 + ({value})"), true);
        let back = main_with(CALLS, "hook()", true);
        let results = edited(&[("main", &before), ("hooks", HOOKS)], &[], &[("main", &edit), ("main", &back)]);
        assert!(!results[0].0, "{declaration} expected a full link:\n{}", results[0].1);
    }
}

/// An entry of the list and what refers to it, in an object of its own: the entries of one object are in one section,
/// which is kept whole.
fn entry(n: usize) -> String {
    format!(
        "__attribute__((section(\"hooks\"))) int entry{n}[1] = {{{n}}};\nint *use{n}(void) {{ return entry{n}; }}\n"
    )
}
const WALK: &str = "extern int __start_hooks[], __stop_hooks[]; int *use1(void); int *use2(void); int *use3(void);\n\
                    static int sum(void) { int s = *use1() * 0; for (int *p = __start_hooks; p < __stop_hooks; p++) s = s * 10 + *p; return s; }";

/// A list the program walks (one entry is always used: without any, its bounds are undefined). Whatever an edit takes away or brings back, the
/// program must find the entries a cold link leaves it.
#[test]
fn a_walked_list_has_the_entries_of_a_cold_link() {
    for flags in [&["-Wl,-z,start-stop-gc"][..], &["-Wl,-z,nostart-stop-gc"][..], &[][..]] {
        let with = |value: &str, long| main_with(WALK, value, long);
        let before = with("sum() + *use2() * 0 + *use3() * 0", false);
        let edits = [
            with("sum() + *use3() * 0", true),
            with("sum()", true),
            with("sum() + *use2() * 0", true),
            with("sum() + *use2() * 0 + *use3() * 0", false),
        ];
        let edits: Vec<_> = edits.iter().map(|edit| ("main", edit.as_str())).collect();
        let list = [entry(1), entry(2), entry(3)];
        let sources = [("main", before.as_str()), ("one", &list[0]), ("two", &list[1]), ("three", &list[2])];
        let results = edited(&sources, flags, &edits);
        // The program can tell what the link kept.
        if flags == ["-Wl,-z,start-stop-gc"] {
            let printed: Vec<_> = results.iter().map(|(_, _, printed)| printed.as_str()).collect();
            assert_eq!(printed, ["1 13\n", "1 1\n", "1 12\n", "1 123\n"]);
        }
    }
}

/// Another object walks the list, called or not, and the edited one alone
/// refers to an entry.
#[test]
fn a_list_walked_elsewhere_is_still_one() {
    let walker = "extern int __start_hooks[], __stop_hooks[]; int *use1(void);\nint sum(void) { int s = *use1() * 0; for (int *p = __start_hooks; p < __stop_hooks; p++) s = s * 10 + *p; return s; }\n";
    let names = "int sum(void); int *use2(void); int *use3(void);";
    for flags in [&["-Wl,-z,start-stop-gc"][..], &["-Wl,-z,nostart-stop-gc"][..]] {
        for (before, after) in [
            ("sum() + *use2() * 0", "sum()"),
            ("sum()", "sum() + *use2() * 0"),
            ("*use2()", "*use2() + *use3()"),
            ("*use2()", "sum() + *use3() * 0"),
        ] {
            let (before, after) = (main_with(names, before, false), main_with(names, after, true));
            let list = [entry(1), entry(2), entry(3)];
            let sources = [
                ("main", before.as_str()),
                ("walk", walker),
                ("one", &list[0]),
                ("two", &list[1]),
                ("three", &list[2]),
            ];
            edited(&sources, flags, &[("main", &after), ("main", &before), ("main", &after)]);
        }
    }
}

/// A shared library asks where the section starts, or the command line does.
#[test]
fn bounds_named_outside_the_objects_count() {
    let library = ["-L.", "-lbounds", "-Wl,--export-dynamic"];
    let names = format!("{CALLS} int bounds(void);");
    let (before, after) = (main_with(&names, "hook() + bounds()", false), main_with(&names, "bounds() * 10", true));
    edited(&[("main", &before), ("hooks", HOOKS)], &library, &[("main", &after), ("main", &before)]);

    let sized = ["-Wl,--defsym=hooks_size=SIZEOF(hooks)"];
    let names = format!("{CALLS} extern char hooks_size[];");
    let value = |calls: &str| format!("{calls} * 1000 + (long)hooks_size");
    let before = main_with(&names, &value("(hook() + other())"), false);
    let after = main_with(&names, &value("hook()"), true);
    let flags = [&sized[..], &["-no-pie"]].concat();
    edited(&[("main", &before), ("hooks", HOOKS)], &flags, &[("main", &after), ("main", &before)]);
}
