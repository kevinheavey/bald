#![cfg(target_os = "linux")]
use crate::support::{checked, scratch, write};
use bald_test_support_base::elf_tools::available;
use std::process::Command;

const ENTRY: &str = "int f4(int); int f9(int); int g(int);\n\
    void _start(void) { int r = f4(1) CALLS; \
    __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(r & 255)); __builtin_unreachable(); }\n";

/// Link `sources` and an entry whose `_start` adds `calls` to `f4(1)`,
/// relink once the entry drops `calls`, and check the relinked image exits
/// as a fresh link of the same objects does: with `expected`.
fn relink_without(sources: &[(&str, &str)], calls: &str, expected: i32) {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    for (name, source) in sources {
        write(dir, name, source);
    }
    // Unoptimized, as a debug build is, so that every call stays a call.
    let compile = |files: &[&str]| checked(dir, "gcc", "0", &[&["-O0", "-ffunction-sections", "-c"], files].concat());
    write(dir, "entry.c", &ENTRY.replace("CALLS", calls));
    let names: Vec<&str> = sources.iter().map(|(name, _)| *name).collect();
    compile(&[&names[..], &["entry.c"]].concat());
    let objects: Vec<String> = names.iter().map(|name| name.replace(".c", ".o")).collect();
    let link = |out: &str, cache: &str, extra: &[&str]| {
        let objects: Vec<&str> = objects.iter().map(String::as_str).chain(["entry.o"]).collect();
        let options = ["--incremental", "--no-fork", "-static", "-e", "_start", "--gc-sections", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &objects, extra].concat())
    };
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    link("out", cache, &[]);
    write(dir, "entry.c", &ENTRY.replace("CALLS", ""));
    compile(&["entry.c"]);
    let stats = link("out", cache, &["--stats"]);
    link("fresh", "0", &[]);
    let status = |image: &str| Command::new(dir.join(image)).current_dir(dir).status().unwrap();
    let fresh = status("fresh");
    assert_eq!(fresh.code(), Some(expected), "fresh: {fresh:?}");
    let relinked = status("out");
    assert_eq!(relinked.code(), fresh.code(), "relinked image {relinked:?} after:\n{stats}");
}

const CHAIN: &str = "int f12(int);\nint f11(int x) { return f12(x) * 2; }\nint f9(int x) { return f11(x) + 3; }\n";

/// A full link that collects unused sections notes one chain from a root to
/// each section it keeps. `f12` is first reached through `f9` and `f11`,
/// and `f4`, in an object that does not change, calls it too. When the edit
/// drops the only call to `f9`, the noted chain breaks, but `f4` still keeps
/// `f12`: the re-placed image must keep it and the call to it, as a full link
/// does, rather than leave the call aimed at the gap where `f12` was.
#[test]
fn replace_keeps_a_section_an_unchanged_object_still_uses_after_its_noted_chain_breaks() {
    let b = format!("{CHAIN}int f12(int x) {{ return x + 5; }}\n");
    relink_without(&[("a.c", "int f12(int);\nint f4(int x) { return f12(x) + 1; }\n"), ("b.c", &b)], "+ f9(2)", 7);
}

/// As above, with `f12` calling `g` in a third object, whose only other
/// call the edit drops as well: `g` loses what the record says used it,
/// yet `f12`, which stays, still calls it.
#[test]
fn replace_keeps_what_a_surviving_section_calls_when_the_edit_drops_its_other_use() {
    let b = format!("int g(int);\n{CHAIN}int f12(int x) {{ return g(x) + 5; }}\n");
    let sources = [
        ("a.c", "int f12(int);\nint f4(int x) { return f12(x) + 1; }\n"),
        ("b.c", b.as_str()),
        ("d.c", "int g(int x) { return x * 7; }\n"),
    ];
    relink_without(&sources, "+ f9(2) + g(1)", 13);
}

/// Rebuilding an archive because one member changed leaves its other
/// members as they were. Here `f2` in a plain object stops calling `f8`, and
/// `f8` itself changes, in a member of `libu.a`; `f5`, in another member of
/// the same archive, still calls `f8`. The re-placed image must keep `f8`, as
/// a full link does: the unchanged member's call counts though its archive
/// changed.
#[test]
fn replace_keeps_what_an_unchanged_member_of_a_rebuilt_archive_still_calls() {
    bald_test_support_host_tools::skip_unless!(
        available("gcc") && available("ar"),
        "skipping: gcc or ar not available"
    );
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    write(
        dir,
        "entry.c",
        "int f2(int); int f5(int);\nvoid _start(void) { int r = f2(1) + f5(2); \
         __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(r & 255)); __builtin_unreachable(); }\n",
    );
    write(dir, "u0.c", "int f8(int);\nint f2(int x) { return x + f8(x); }\n");
    write(dir, "u1.c", "int f8(int);\nint f5(int x) { return x + f8(x); }\n");
    write(dir, "u2.c", "int f8(int x) { return x * 3; }\n");
    // Optimized: unoptimized, the patch lays `u1` out again, which hides the miss.
    let compile = |files: &[&str]| checked(dir, "gcc", "0", &[&["-O1", "-ffunction-sections", "-c"], files].concat());
    let archive = || {
        let _ = std::fs::remove_file(dir.join("libu.a"));
        checked(dir, "ar", "0", &["rcs", "libu.a", "u1.o", "u2.o"]);
    };
    compile(&["entry.c", "u0.c", "u1.c", "u2.c"]);
    archive();
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let link = |out: &str, cache: &str, extra: &[&str]| {
        let options = ["--incremental", "--no-fork", "-static", "-e", "_start", "--gc-sections", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &["entry.o", "u0.o", "libu.a"], extra].concat())
    };
    link("out", cache, &[]);
    write(dir, "u0.c", "int f2(int x) { return x; }\n");
    write(dir, "u2.c", "int f8(int x) { return x * 5; }\n");
    compile(&["u0.c", "u2.c"]);
    archive();
    let stats = link("out", cache, &["--stats"]);
    link("fresh", "0", &[]);
    let status = |image: &str| Command::new(dir.join(image)).current_dir(dir).status().unwrap();
    let fresh = status("fresh");
    assert_eq!(fresh.code(), Some(13), "fresh: {fresh:?}");
    let relinked = status("out");
    assert_eq!(relinked.code(), fresh.code(), "relinked image {relinked:?} after:\n{stats}");
}

/// A patch that lays the entry's object out again leaves no chain on
/// record through it, its root included: what it calls holds by what the
/// patch recorded of it. Here `_start` calls a weak `f10`, which calls `f19`;
/// the first edit lays the entry out again, and the second drops `f18`'s
/// call to `f19`, beside it in the changed object. `f10` still calls `f19`:
/// the re-placed image must keep it, as a full link does.
#[test]
fn replace_keeps_what_a_weak_function_called_from_a_relaid_entry_still_calls() {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let entry = |extra: i32| {
        format!(
            "int f10(int); int f18(int);\nvoid _start(void) {{ int r = f10(1) + f18(2) + {extra}; \
             __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(r & 255)); __builtin_unreachable(); }}\n"
        )
    };
    write(dir, "a.c", "int f19(int);\n__attribute__((weak)) int f10(int x) { return f19(x) + 1; }\n");
    write(dir, "b.c", "int f19(int x) { return x + 5; }\nint f18(int x) { return f19(x) * 2; }\n");
    write(dir, "entry.c", &entry(0));
    // Unoptimized, as a debug build is, so that every call stays a call.
    let compile = |files: &[&str]| checked(dir, "gcc", "0", &[&["-O0", "-ffunction-sections", "-c"], files].concat());
    compile(&["a.c", "b.c", "entry.c"]);
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let link = |out: &str, cache: &str, extra: &[&str]| {
        let options = ["--incremental", "--no-fork", "-static", "-e", "_start", "--gc-sections", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &["a.o", "b.o", "entry.o"], extra].concat())
    };
    link("out", cache, &[]);
    write(dir, "entry.c", &entry(1));
    compile(&["entry.c"]);
    link("out", cache, &[]);
    write(dir, "b.c", "int f19(int x) { return x + 5; }\nint f18(int x) { return x * 2; }\n");
    compile(&["b.c"]);
    let stats = link("out", cache, &["--stats"]);
    link("fresh", "0", &[]);
    let status = |image: &str| Command::new(dir.join(image)).current_dir(dir).status().unwrap();
    let fresh = status("fresh");
    assert_eq!(fresh.code(), Some(12), "fresh: {fresh:?}");
    let relinked = status("out");
    assert_eq!(relinked.code(), fresh.code(), "relinked image {relinked:?} after:\n{stats}");
}

/// `b` holds the strong `f` that beats `a`'s weak copy, and the edit drops
/// `h`'s call to it. `g`, in `a`'s single text section beside its losing
/// copy, still calls `f`, which reaches `b`'s: the re-placed image must keep
/// `f` at an address `g`'s call still reaches, as a full link does, rather
/// than count that call as `a` calling its own copy.
#[test]
fn replace_keeps_a_strong_definition_an_unchanged_losing_weak_copy_still_calls() {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let b = |call: &str| {
        format!(
            "void mix(unsigned long long);\nint f(int x) {{ mix(696708ULL + (unsigned)x); return (x ^ 696708) & 0xffff; }}\n\
             int h(int x) {{ return {call} & 0xffff; }}\nint k(int x) {{ return x; }}\n"
        )
    };
    write(
        dir,
        "a.c",
        "__attribute__((weak)) int f(int x) { return x * 19 - 3; }\nint g(int x) { return f(x & 0xff) + x; }\n",
    );
    write(dir, "b.c", &b("f(x * 62 - 72)"));
    write(
        dir,
        "entry.c",
        "unsigned long long sum = 1469598103934665603ULL;\n\
         void mix(unsigned long long v) { sum = (sum ^ v) * 1099511628211ULL; }\nint g(int);\n\
         void _start(void) { for (int i = 0; i < 3; i++) mix(g(i)); \
         __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"((int)(sum & 255))); __builtin_unreachable(); }\n",
    );
    // One text section an object, so `g`'s call to `f` stays inside `a`'s.
    let compile = |files: &[&str]| {
        checked(dir, "gcc", "0", &[&["-O1", "-fno-function-sections", "-fdata-sections", "-c"], files].concat())
    };
    compile(&["a.c", "b.c", "entry.c"]);
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let link = |out: &str, cache: &str, extra: &[&str]| {
        let options = ["--incremental", "--no-fork", "-static", "-e", "_start", "--gc-sections", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &["b.o", "a.o", "entry.o"], extra].concat())
    };
    link("out", cache, &[]);
    write(dir, "b.c", &b("(x * 29 - 294)"));
    compile(&["b.c"]);
    let stats = link("out", cache, &["--stats"]);
    link("fresh", "0", &[]);
    let status = |image: &str| Command::new(dir.join(image)).current_dir(dir).status().unwrap();
    let fresh = status("fresh");
    assert_eq!(fresh.code(), Some(162), "fresh: {fresh:?}");
    let relinked = status("out");
    assert_eq!(relinked.code(), fresh.code(), "relinked image {relinked:?} after:\n{stats}");
}

/// A function a re-place moves to another object leaves a jump at its old
/// place in the object it left, which the new owner's code is bound to. A
/// weak copy of another name in the same patch has the plan elect owners,
/// which once hid the move: a later edit of only the old owner freed its
/// old range, the jump with it, and the new owner's call trapped.
#[test]
fn replace_keeps_a_moved_functions_jump_when_its_old_object_changes_again() {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let entry = |call: &str| {
        format!(
            "unsigned long long sum = 1469598103934665603ULL;\n\
             void mix(unsigned long long v) {{ sum = (sum ^ v) * 1099511628211ULL; }}\nint ea(int); int ec(int);\n\
             void _start(void) {{ for (int i = 0; i < 3; i++) {{ {call} }} \
             __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"((int)(sum & 255))); __builtin_unreachable(); }}\n"
        )
    };
    let six = "int f6(int x) { int r = x * 79 - 93; mix((unsigned)r); return r & 0xffff; }\n";
    let two = "int f2(int x) { mix(211494ULL + (unsigned)x); return (x ^ 211494) & 0xffff; }\n";
    let states = [
        [
            format!("void mix(unsigned long long);\n{two}{six}int ea(int x) {{ return x; }}\n"),
            "int f13(int x) { return x * 57 - 83; }\n".to_owned(),
            "int ec(int x) { return x; }\n".to_owned(),
            entry("mix(ea(i));"),
        ],
        [
            format!(
                "void mix(unsigned long long);\nint f13(int x) {{ return (x ^ 484414) & 0xffff; }}\n{two}int ea(int x) {{ return x; }}\n"
            ),
            "__attribute__((weak)) int f13(int x) { return x * 57 - 83; }\n".to_owned(),
            format!("void mix(unsigned long long);\n{six}int ec(int x) {{ return x + f6(x & 0xff); }}\n"),
            entry(""),
        ],
        [
            "int f13(int x) { return (x ^ 484414) & 0xffff; }\nint ea(int x) { return x; }\n".to_owned(),
            "__attribute__((weak)) int f13(int x) { return x * 57 - 83; }\n".to_owned(),
            format!("void mix(unsigned long long);\n{six}int ec(int x) {{ return x + f6(x & 0xff); }}\n"),
            entry("mix(ec(i));"),
        ],
    ];
    let names = ["a.c", "b.c", "c.c", "entry.c"];
    let objects = ["a.o", "b.o", "c.o", "entry.o"];
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let link = |out: &str, cache: &str, extra: &[&str]| {
        let options = ["--incremental", "--no-fork", "-static", "-e", "_start", "--gc-sections", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &objects, extra].concat())
    };
    let mut stats = String::new();
    for state in &states {
        for (name, source) in names.iter().zip(state) {
            write(dir, name, source);
        }
        checked(dir, "gcc", "0", &[&["-O1", "-fno-function-sections", "-fdata-sections", "-c"], &names[..]].concat());
        stats = link("out", cache, &["--stats"]);
    }
    link("fresh", "0", &[]);
    let status = |image: &str| Command::new(dir.join(image)).current_dir(dir).status().unwrap();
    let fresh = status("fresh");
    assert!(fresh.code().is_some(), "fresh: {fresh:?}");
    let relinked = status("out");
    assert_eq!(relinked.code(), fresh.code(), "relinked image {relinked:?} after:\n{stats}");
}

/// Initially the edited entry calls the callee directly and through an
/// unchanged member. The member's parent path goes through the entry, so
/// recovering its surviving call requires reading the member again.
fn relink_through_member(depth: usize, rename: bool) {
    bald_test_support_host_tools::skip_unless!(
        available("gcc") && available("ar"),
        "skipping: gcc or ar not available"
    );
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let compile = |file: &str| checked(dir, "gcc", "0", &["-O0", "-ffunction-sections", "-c", file]);
    let mut member = String::from("int callee(int);\n");
    let mut from = "callee".to_owned();
    for index in 0..depth {
        let local = if index == 0 { "" } else { "static " };
        member.push_str(&format!("{local}int step{index}(int x) {{ return {from}(x) + 1; }}\n"));
        from = format!("step{index}");
    }
    member.push_str(&format!("int caller(int x) {{ return x + {from}(x); }}\n"));
    write(dir, "member.c", &member);
    compile("member.c");
    let archive = |session: &str| {
        let name = format!("lib.02d829b2u57j508eutiwnebzm.{session}.rcgu.o");
        std::fs::copy(dir.join("member.o"), dir.join(&name)).unwrap();
        checked(dir, "ar", "0", &["rcs", "lib.rlib", &name]);
    };
    let entry = |calls: &str, extra: i32| {
        write(
            dir,
            "entry.c",
            &format!(
                "int callee(int); int caller(int); int step0(int);\n\
             void _start(void) {{ int r = {calls}caller(2); \
             __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(r & 255)); __builtin_unreachable(); }}\n\
             int callee(int x) {{ return x * 5 + {extra}; }}\n"
            ),
        );
        compile("entry.c");
    };
    let link = |out: &str, cache: &str| {
        checked(
            dir,
            "./ld",
            cache,
            &[
                "--incremental",
                "--no-fork",
                "--threads=1",
                "--stats",
                "-static",
                "-e",
                "_start",
                "--gc-sections",
                "-o",
                out,
                "entry.o",
                "lib.rlib",
            ],
        )
    };
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    archive("0ei4v51");
    entry(if depth == 0 { "callee(1) + " } else { "callee(1) + step0(1) + " }, 0);
    link("out", cache);
    if rename {
        std::fs::remove_file(dir.join("lib.rlib")).unwrap();
        archive("17lsz2s");
    }
    entry("", 3);
    let stats = link("out", cache);
    link("fresh", "0");
    let status = |image: &str| Command::new(dir.join(image)).current_dir(dir).status().unwrap();
    let fresh = status("fresh");
    assert_eq!(fresh.code(), Some(((15 + depth) & 255) as i32), "fresh: {fresh:?}");
    let relinked = status("out");
    assert_eq!(relinked.code(), fresh.code(), "relinked image {relinked:?} after:\n{stats}");
    if rename {
        assert!(stats.contains("replace-link"), "a session rename should allow re-placement:\n{stats}");
    }
}

#[test]
fn replace_recovers_a_caller_after_rustc_renames_the_unchanged_member() {
    relink_through_member(0, true);
}

#[test]
fn replace_preserves_the_callee_when_the_reverse_walk_runs_out_of_visits() {
    // The edit breaks the direct path to step0. Its remaining root is
    // beyond the reverse walk's 256 visits, through caller and step255.
    relink_through_member(256, false);
}
