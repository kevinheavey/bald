#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use crate::support::bald_bin;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::path::{Path, PathBuf};
use std::process::Command;

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("bald-audit34-incrrun-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compile(dir: &Path, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let src = dir.join(format!("{name}.c"));
    let _ = std::fs::remove_file(&src);
    std::fs::write(&src, source).unwrap();
    let obj = dir.join(format!("{name}.o"));
    let _ = std::fs::remove_file(&obj);
    Command::new("gcc").args(flags).arg("-c").arg(&src).arg("-o").arg(&obj).checked_output();
    obj
}

fn link(dir: &Path, flags: &[&str], objects: &[&Path], out: &Path, cache: bool) -> String {
    let bin = bald_bin(dir);
    if flags.contains(&"-fuse-ld=lld") {
        bald_as(&bin, "ld.lld");
    }
    let mut cmd = Command::new("gcc");
    cmd.current_dir(dir).arg("-B").arg(bin).args(flags).args(objects).arg("-o").arg(out);
    cmd.args(["-Wl,--incremental", "-Wl,--no-fork", "-Wl,--stats"]);
    if !cache {
        cmd.env("BALD_CACHE", "0");
    }
    let o = cmd.output().unwrap();
    let log = String::from_utf8_lossy(&o.stderr).into_owned();
    assert!(o.status.success(), "link: {log}");
    log
}

/// Exit status (or signal) and standard output of a program.
fn run(exe: &Path) -> (String, String) {
    use std::os::unix::process::ExitStatusExt;
    let o = Command::new(exe).output().unwrap();
    let status = match (o.status.code(), o.status.signal()) {
        (Some(code), _) => format!("exit {code}"),
        (None, Some(signal)) => format!("signal {signal}"),
        (None, None) => "unknown".into(),
    };
    (status, String::from_utf8_lossy(&o.stdout).into_owned())
}

/// Links `before` incrementally, swaps in `after` for the object named
/// `edited`, relinks, and returns (relink log, relinked run, cold run).
fn relink_and_compare(
    tag: &str,
    flags: (&[&str], &str),
    sources: &[(&str, &str)],
    edited: (&str, &str),
) -> (String, (String, String), (String, String)) {
    let dir = scratch(tag);
    let cflags = ["-O1", flags.1, "-ffunction-sections", "-fdata-sections"];
    let objects: Vec<PathBuf> = sources.iter().map(|(name, src)| compile(&dir, name, src, &cflags)).collect();
    let objects: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
    let exe = dir.join("out");
    link(&dir, flags.0, &objects, &exe, true);
    compile(&dir, edited.0, edited.1, &cflags);
    let log = link(&dir, flags.0, &objects, &exe, true);
    let fresh = dir.join("cold");
    link(&dir, flags.0, &objects, &fresh, false);
    let result = (log, run(&exe), run(&fresh));
    let _ = std::fs::remove_dir_all(&dir);
    result
}

const WEAK_MAIN: &str = r#"#include <stdio.h>
extern int hook(void) __attribute__((weak));
int other(void);
int main(void) { printf("hook=%d other=%d\n", hook ? hook() : -1, other()); return 0; }
"#;
const WEAK_LIB_BEFORE: &str = "int other(void) { return 7; }\n";
const WEAK_LIB_AFTER: &str = "int hook(void) { return 99; }\nint other(void) { return 7; }\n";

/// A weak undefined reference binds to a definition that any object in the link
/// provides (ELF gABI symbol resolution; GNU ld 2.42 and LLD 23 alike).
#[test]
fn a34_incrrun_01_newly_defined_weak_undefined_name_rebinds_unchanged_code() {
    let (log, relinked, cold) = relink_and_compare(
        "weakundef",
        (&["-no-pie"], "-fno-pie"),
        &[("main", WEAK_MAIN), ("lib", WEAK_LIB_BEFORE)],
        ("lib", WEAK_LIB_AFTER),
    );
    assert_eq!(cold, ("exit 0".to_string(), "hook=99 other=7\n".to_string()), "cold link");
    assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
    assert!(log.contains("hook was unresolved in unchanged code"), "expected binding fallback:\n{log}");
}

const IFUNC_MAIN: &str =
    "#include <stdio.h>\nint get(void);\nint main(void) { printf(\"get=%d\\n\", get()); return 0; }\n";
const IFUNC_LIB_BEFORE: &str = r#"static int impl(void) { return 42; }
static int (*resolve(void))(void) { return impl; }
int ifn(void) __attribute__((ifunc("resolve")));
int get(void) { return ifn() + 1; }
"#;
const IFUNC_LIB_AFTER: &str = "int get(void) { return 1; }\n";

/// An executable's `R_X86_64_IRELATIVE` relocations name resolvers the loader
/// calls at start-up, so an image that no longer defines the indirect function
/// must not keep its relocation (or its export), and the resolver it names must
/// still be code.
#[test]
fn a34_incrrun_02_dropping_an_exported_ifunc_keeps_its_irelative_on_freed_code() {
    let (log, relinked, cold) = relink_and_compare(
        "ifunc",
        (&["-no-pie", "-Wl,--export-dynamic"], "-fno-pie"),
        &[("main", IFUNC_MAIN), ("lib", IFUNC_LIB_BEFORE)],
        ("lib", IFUNC_LIB_AFTER),
    );
    assert_eq!(cold, ("exit 0".to_string(), "get=1\n".to_string()), "cold link");
    assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
    assert!(log.contains("an old indirect function needs a full link"), "expected IFUNC fallback:\n{log}");
}

const ETEXT_MAIN: &str = r#"#include <stdio.h>
#include <stdint.h>
extern char __executable_start[], __etext[];
void *gptr(void);
int gval(int);
int main(void) {
    uintptr_t p = (uintptr_t)gptr();
    printf("in-text=%d v=%d\n", p >= (uintptr_t)__executable_start && p < (uintptr_t)__etext, gval(1));
    return 0;
}
"#;
const ETEXT_LIB_BEFORE: &str = r#"static int g(int x) { return x + 1; }
int (*volatile gp)(int) = g;
void *gptr(void) { return (void *)gp; }
int gval(int x) { return gp(x); }
"#;
const ETEXT_LIB_AFTER: &str = r#"static int g(int x) {
    volatile int s = 0;
    for (int i = 0; i < x + 40; i++) s += i * i ^ x;
    if (s == 12345) s++;
    return x + 2 + s * 0;
}
int (*volatile gp)(int) = g;
void *gptr(void) { return (void *)gp; }
int gval(int x) { return gp(x); }
"#;

#[test]
fn a34_incrrun_03_unchanged_reader_of_dunder_etext_sees_moved_code_outside_text() {
    // Retain the original loop and exercise deterministic byte growth too;
    // both must reach the text-bound proof, not an unrelated alignment decline.
    let filler =
        ETEXT_LIB_BEFORE.replace("return x + 1;", "__asm__ volatile(\".rept 128; nop; .endr\"); return x + 2;");
    let mut wrong = Vec::new();
    for (growth, after) in [("loop", ETEXT_LIB_AFTER), ("filler", filler.as_str())] {
        for flags in [(&["-pie"][..], "-fPIE"), (&["-no-pie"][..], "-fno-pie")] {
            let (log, relinked, cold) =
                relink_and_compare("etext", flags, &[("main", ETEXT_MAIN), ("lib", ETEXT_LIB_BEFORE)], ("lib", after));
            assert_eq!(
                cold,
                ("exit 0".to_string(), "in-text=1 v=3\n".to_string()),
                "{growth} {:?}: cold link",
                flags.0
            );
            assert!(
                log.contains("__etext is bound in unchanged code"),
                "{growth} {:?}: expected text-bound fallback:\n{log}",
                flags.0
            );
            if relinked != cold {
                wrong.push(format!("{growth} {:?}: relinked {relinked:?}, cold {cold:?}; relink log:\n{log}", flags.0));
            }
        }
    }
    assert!(wrong.is_empty(), "the relinked program differs from the cold link:\n{}", wrong.join("\n"));
}

/// A function body with `n` volatile steps, so that it is large enough to
/// keep a thunk when it moves.
fn grown(name: &str, k: u32, n: u32) -> String {
    let steps: String =
        (0..n).map(|j| format!("{{ volatile int t{j} = x * {}; x ^= t{j} >> {}; }} ", k + j, j % 5)).collect();
    format!("int {name}(int x) {{ {steps}return x * 3 + {k}; }}\n")
}

const MOVE_MAIN: &str = r#"#include <stdio.h>
int f1(int); int f6(int); int f2(int);
int main(void) { printf("f1=%d f6=%d f2=%d\n", f1(5), f6(5), f2(5)); return 0; }
"#;
const MOVE_B: &str = "int f1(int);\nint f2(int x) { return x + f1(x & 3); }\n";
const ANCHOR: &str = "int anchor(void) { return 0; }\n";
const RECEIVER_MAIN: &str = r#"#include <stdio.h>
int f3(int); int f6(int);
int main(void) { printf("f3=%d f6=%d\n", f3(5), f6(5)); return 0; }
"#;
const RECEIVER_A: &str = "int anchor_a(void) { return 1; }\n";
const RECEIVER_B: &str = "int f6(int x) { return x * 3 + 107; }\nint anchor_b(void) { return 2; }\n";

/// Every call to a defined function reaches its code. A re-placing patch keeps
/// a moved function's address when it moves to another changed object, so the
/// code at and around that address must stay live for as long as anything calls
/// it.
#[test]
fn a34_incrrun_04_repatching_an_object_traps_a_function_an_earlier_patch_moved_out_of_it() {
    let donor_a = [
        format!("{}{}{ANCHOR}", grown("f1", 494, 4), grown("f6", 453, 8)),
        format!("{}{ANCHOR}", grown("f1", 494, 4)),
        format!("{}{ANCHOR}", grown("f1", 756, 4)),
    ];
    let donor_b = [MOVE_B.to_string(), format!("{MOVE_B}{}", grown("f6", 453, 8))];
    let receiver_a = [
        RECEIVER_A.to_string(),
        format!("int f3(int x) {{ return x * 3 + 268; }}\n{RECEIVER_A}"),
        format!("int f3(int x) {{ return x * 3 + 681; }}\n{RECEIVER_A}"),
    ];
    let receiver_b = [format!("int f3(int x) {{ return x * 3 + 268; }}\n{RECEIVER_B}"), RECEIVER_B.to_string()];
    let mut wrong = Vec::new();
    for (case, main_src, a_steps, b_steps) in
        [("donor", MOVE_MAIN, &donor_a, &donor_b), ("receiver", RECEIVER_MAIN, &receiver_a, &receiver_b)]
    {
        for (flag, cflag) in [("-no-pie", "-fno-pie"), ("-pie", "-fPIE")] {
            let dir = scratch(&format!("move-{case}{flag}"));
            let cflags = ["-O1", cflag];
            let main = compile(&dir, "main", main_src, &cflags);
            let a = compile(&dir, "a", &a_steps[0], &cflags);
            let b = compile(&dir, "b", &b_steps[0], &cflags);
            let unrelated = compile(&dir, "unrelated", "int unrelated(void){return 1;}\n", &cflags);
            let exe = dir.join("out");
            let objects = [main.as_path(), a.as_path(), b.as_path(), unrelated.as_path()];
            link(&dir, &[flag], &objects, &exe, true);
            compile(&dir, "a", &a_steps[1], &cflags);
            compile(&dir, "b", &b_steps[1], &cflags);
            let moved = link(&dir, &[flag], &objects, &exe, true);
            let after_move = run(&exe);
            compile(&dir, "unrelated", "int unrelated(void){return 2;}\n", &cflags);
            let safe = link(&dir, &[flag], &objects, &exe, true);
            assert!(
                safe.contains("replace-link") || safe.contains("patch-link"),
                "unrelated edit must still patch:\n{safe}"
            );
            assert_eq!(run(&exe), after_move, "{case} {flag}: unrelated edit after donation");
            compile(&dir, "a", &a_steps[2], &cflags);
            let log = link(&dir, &[flag], &objects, &exe, true);
            let fresh = dir.join("cold");
            link(&dir, &[flag], &objects, &fresh, false);
            let (relinked, cold) = (run(&exe), run(&fresh));
            let _ = std::fs::remove_dir_all(&dir);
            assert_eq!(after_move.0, "exit 0", "{case} {flag}: after the move; relink log:\n{moved}");
            assert!(moved.contains("replace-link"), "{case} {flag}: first donation must patch:\n{moved}");
            assert!(log.contains("after a donation"), "{case} {flag}: expected ownership fallback:\n{log}");
            assert_eq!(cold.0, "exit 0", "{case} {flag}: cold link");
            if relinked != cold {
                wrong.push(format!("{case} {flag}: relinked {relinked:?}, cold {cold:?}; relink log:\n{log}"));
            }
        }
    }
    assert!(wrong.is_empty(), "the relinked program differs from the cold link:\n{}", wrong.join("\n"));
}

fn library_name_edit(
    name: &str,
    [library, main, before, after]: [&str; 4],
    first: Option<&str>,
    expected: &str,
    fallbacks: &[&str],
    what: &str,
) {
    let mut wrong = Vec::new();
    for (flag, cflag) in [("-pie", "-fPIE"), ("-no-pie", "-fno-pie")] {
        let dir = scratch(&format!("{name}{flag}"));
        let lib_src = write_fixture(dir.join("l.c"), library);
        let built = Command::new("gcc")
            .args(["-shared", "-fPIC", "-O1", "-o"])
            .arg(dir.join("libl.so"))
            .arg(&lib_src)
            .status()
            .unwrap();
        assert!(built.success(), "building libl.so");
        let search = format!("-L{}", dir.display());
        let rpath = format!("-Wl,-rpath,{}", dir.display());
        let flags = [flag, search.as_str(), rpath.as_str()];
        let cflags = ["-O1", cflag];
        let main = compile(&dir, "main", main, &cflags);
        let b = compile(&dir, "b", before, &cflags);
        let lib = Path::new("-ll");
        let objects = [main.as_path(), b.as_path(), lib];
        let exe = dir.join("out");
        link(&dir, &flags, &objects, &exe, true);
        if let Some(first) = first {
            assert_eq!(run(&exe).1, first, "{flag}: first link");
        }
        compile(&dir, "b", after, &cflags);
        let log = link(&dir, &flags, &objects, &exe, true);
        let fresh = dir.join("cold");
        link(&dir, &flags, &objects, &fresh, false);
        let (relinked, cold) = (run(&exe), run(&fresh));
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(cold, ("exit 0".to_string(), expected.to_string()), "{flag}: cold link");
        assert!(fallbacks.iter().any(|fallback| log.contains(fallback)), "expected {what} fallback:\n{log}");
        if relinked != cold {
            wrong.push(format!("{flag}: relinked {relinked:?}, cold {cold:?}; relink log:\n{log}"));
        }
    }
    assert!(wrong.is_empty(), "the relinked program differs from the cold link:\n{}", wrong.join("\n"));
}

const INTERPOSE_LIB: &str = "int foo(void) { return 1; }\nint callfoo(void) { return foo() * 10; }\n";
const INTERPOSE_MAIN: &str = r#"#include <stdio.h>
int callfoo(void); int other(void);
int main(void) { printf("callfoo=%d other=%d\n", callfoo(), other()); return 0; }
"#;
const INTERPOSE_BEFORE: &str = "int other(void) { return 3; }\n";
const INTERPOSE_AFTER: &str = "int foo(void) { return 2; }\nint other(void) { return 3; }\n";

/// An executable's definition of a name that a linked shared library also
/// defines goes to `.dynsym`, so that it interposes on the library's own
/// (preemptible) references.
#[test]
fn a34_incrrun_05_new_definition_of_a_library_defined_name_does_not_interpose() {
    library_name_edit(
        "interpose",
        [INTERPOSE_LIB, INTERPOSE_MAIN, INTERPOSE_BEFORE, INTERPOSE_AFTER],
        None,
        "callfoo=20 other=3\n",
        &["the image would export foo over a shared-library definition"],
        "export",
    );
}

const UNHIDE_LIB: &str = "int shared_fn(void) { return 1; }\nint callsf(void) { return shared_fn() * 10; }\n";
const UNHIDE_MAIN: &str = r#"#include <stdio.h>
int callsf(void); int other(void);
int shared_fn(void) { return 2; }
int main(void) { printf("callsf=%d other=%d\n", callsf(), other()); return 0; }
"#;
const UNHIDE_BEFORE: &str =
    "__attribute__((visibility(\"hidden\"))) int shared_fn(void);\nint other(void) { return shared_fn() + 1; }\n";
const UNHIDE_AFTER: &str = "int other(void) { return 3; }\n";

/// A symbol's visibility is the most constraining one any object gives it (ELF
/// gABI). Once no object declares `shared_fn` hidden, it is a
/// default-visibility definition of a name a linked shared library defines, so
/// the executable exports it and it interposes on the library's calls.
#[test]
fn a34_incrrun_06_dropping_a_hidden_reference_does_not_export_a_library_defined_name() {
    library_name_edit(
        "unhide",
        [UNHIDE_LIB, UNHIDE_MAIN, UNHIDE_BEFORE, UNHIDE_AFTER],
        Some("callsf=10 other=3\n"),
        "callsf=20 other=3\n",
        &["a dropped undefined visibility needs a full link", "loses the view that hid it"],
        "visibility",
    );
}

/// New names without unchanged readers remain safe, including a new weak
/// binding consumed only by the changed object itself.
#[test]
fn safe_code_and_new_private_bindings_still_take_replacing_patches() {
    for flags in [(&["-pie"][..], "-fPIE"), (&["-no-pie"][..], "-fno-pie")] {
        let before = if flags.1 == "-fno-pie" {
            "extern int hook(void) __attribute__((weak)); int value(void){return hook ? hook() : 7;}\n"
        } else {
            "int value(void){return 7;}\n"
        };
        let (log, relinked, cold) = relink_and_compare(
            "safe-bindings",
            flags,
            &[
                ("main", "#include <stdio.h>\nint value(void); int main(void){printf(\"%d\\n\",value());return 0;}\n"),
                ("lib", before),
            ],
            ("lib", "int hook(void){return 9;} int unused_new(void){return 11;} int value(void){return hook();}\n"),
        );
        assert_eq!(cold, ("exit 0".to_string(), "9\n".to_string()));
        assert_eq!(relinked, cold, "{log}");
        assert!(log.contains("replace-link"), "safe edit must retain re-placement:\n{log}");
    }
}

#[test]
fn unchanged_ifunc_resolvers_do_not_disable_other_objects_replacing_patches() {
    let (log, relinked, cold) = relink_and_compare(
        "safe-ifunc-owner",
        (&["-no-pie", "-Wl,--export-dynamic"], "-fno-pie"),
        &[("main", IFUNC_MAIN), ("lib", IFUNC_LIB_BEFORE), ("other", "int other(void){return 1;}\n")],
        ("other", &grown("other", 17, 8)),
    );
    assert_eq!(cold, ("exit 0".to_string(), "get=43\n".to_string()));
    assert_eq!(relinked, cold, "{log}");
    assert!(log.contains("replace-link"), "an unchanged IFUNC owner must not disable safe edits:\n{log}");
}

const CHECKED_FLAG: &str = "int enabled = 1; int other = 2;\n";
const CHECKED_MAIN: &str = r#"#include <stdio.h>
extern int enabled;
__attribute__((weak, visibility("hidden"))) int *check = &enabled;
int get(void);
int main(void) { printf("get=%d check=%d\n", get(), *check); return 0; }
"#;
const CHECKED_LIB: &str = r#"extern int enabled, other;
__attribute__((section(".data"))) int *before = &other;
__attribute__((weak, visibility("hidden"), section(".data"))) int *check = &enabled;
__attribute__((section(".data"))) int *after = &other;
int get(void) { return 1; }
"#;

/// LLVM's headers give nearly every object a weak hidden pointer to a flag of
/// its build. An edited object's copy that points where the image's does is no
/// new choice for input order to make, so the edit is patched. The copy shares
/// `.data` with the object's other pointers, as in a build without
/// `-fdata-sections`.
#[test]
fn a_weak_pointer_copy_to_an_unchanged_flag_is_the_images_copy() {
    for flags in [(&["-no-pie"][..], "-fno-pie"), (&["-pie"][..], "-fPIE")] {
        // More code than the function's slot has room for.
        let sum = "x += x % 3; ".repeat(200);
        let edited = CHECKED_LIB.replace("return 1;", &format!("volatile int x = 41; {sum}return x ? 42 : 0;"));
        for sources in [
            [("main", CHECKED_MAIN), ("lib", CHECKED_LIB), ("flag", CHECKED_FLAG)],
            [("lib", CHECKED_LIB), ("main", CHECKED_MAIN), ("flag", CHECKED_FLAG)],
        ] {
            let (log, relinked, cold) = relink_and_compare("weakpointer", flags, &sources, ("lib", &edited));
            assert_eq!(cold, ("exit 0".to_string(), "get=42 check=1\n".to_string()), "cold link");
            assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
            assert!(log.contains("replace-link"), "expected a patch:\n{log}");
        }
    }
}

/// Two members of one archive with such a copy are edited: neither has a place in the command line, and none is needed
/// to tell which copy counts, as the image's is an unchanged object's. The programs are as LLVM's are linked.
#[test]
fn edited_archive_members_with_the_images_weak_pointer_are_patched() {
    let dir = scratch("weakpointer-members");
    bald_as(&bald_bin(&dir), "ld.lld");
    let cflags = ["-O1", "-fPIE", "-ffunction-sections"];
    let member = |name: &str, value: u32| {
        let sum = "x += x % 3; ".repeat(200 * usize::from(value > 9));
        let copy = "extern int enabled; __attribute__((weak, visibility(\"hidden\"))) int *check = &enabled;\n";
        let text = format!("{copy}int {name}(void) {{ volatile int x = 41; {sum}return x ? {value} : 0; }}\n");
        compile(&dir, name, &text, &cflags)
    };
    let archive = dir.join("libmembers.a");
    let pack = |members: [PathBuf; 2]| {
        let _ = std::fs::remove_file(&archive);
        assert!(Command::new("ar").arg("rcs").arg(&archive).args(members).status().unwrap().success());
    };
    let main = CHECKED_MAIN.replace("int get(void);", "int one(void), two(void);").replace("get()", "one() + two()");
    let (main, flag) = (compile(&dir, "main", &main, &cflags), compile(&dir, "flag", CHECKED_FLAG, &cflags));
    for gc in [&["-Wl,--gc-sections"][..], &[]] {
        let (exe, fresh, inputs) = (dir.join("out"), dir.join("fresh"), [&*main, &*archive, &*flag]);
        let _ = std::fs::remove_file(&exe);
        pack([member("one", 1), member("two", 2)]);
        link(&dir, gc, &inputs, &exe, true);
        assert_eq!(run(&exe).1, "get=3 check=1\n");
        pack([member("one", 10), member("two", 20)]);
        let log = link(&dir, gc, &inputs, &exe, true);
        link(&dir, gc, &inputs, &fresh, false);
        assert_eq!(run(&exe), run(&fresh), "{log}");
        assert_eq!(run(&exe).1, "get=30 check=1\n", "{log}");
        assert!(log.contains("replace-link"), "{gc:?}: expected a patch:\n{log}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A copy that points elsewhere is another definition: input order decides.
#[test]
fn a_weak_pointer_copy_to_another_flag_follows_input_order() {
    for flags in [(&["-no-pie"][..], "-fno-pie"), (&["-pie"][..], "-fPIE")] {
        let edited = CHECKED_LIB.replace("*check = &enabled", "*check = &other");
        for (sources, check) in [
            ([("main", CHECKED_MAIN), ("lib", CHECKED_LIB), ("flag", CHECKED_FLAG)], 1),
            ([("lib", CHECKED_LIB), ("main", CHECKED_MAIN), ("flag", CHECKED_FLAG)], 2),
        ] {
            let (log, relinked, cold) = relink_and_compare("weakelsewhere", flags, &sources, ("lib", &edited));
            assert_eq!(cold, ("exit 0".to_string(), format!("get=1 check={check}\n")), "cold link");
            assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
        }
    }
}

/// A flag that the edited object itself defines may move: a full link decides.
#[test]
fn a_weak_pointer_copy_to_a_flag_of_the_edited_object_stays_right() {
    let lib = "int enabled = 1, other = 2;\n__attribute__((weak, visibility(\"hidden\"))) int *check = &enabled;\nint get(void) { return 1; }\n";
    let edited = "int pad[64] = {7}; int other = 2, enabled = 3;\n__attribute__((weak, visibility(\"hidden\"))) int *check = &enabled;\nint get(void) { return pad[0]; }\n";
    for flags in [(&["-no-pie"][..], "-fno-pie"), (&["-pie"][..], "-fPIE")] {
        let (log, relinked, cold) =
            relink_and_compare("weakown", flags, &[("main", CHECKED_MAIN), ("lib", lib)], ("lib", edited));
        assert_eq!(cold, ("exit 0".to_string(), "get=7 check=3\n".to_string()), "cold link");
        assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
    }
}

/// The loader fills the image's pointer, and the file may hold zero there.
/// A null pointer is still another definition, and input order decides.
#[test]
fn a_null_weak_pointer_is_not_a_pointer_the_loader_fills() {
    let main = |target: &str| {
        format!(
            "#include <stdio.h>\nextern char **environ;\nint enabled = 1;\n\
             __attribute__((weak, visibility(\"hidden\"), section(\".data\"))) void *check = &{target};\nint get(void);\n\
             int main(void) {{ printf(\"get=%d check=%d\\n\", get(), check != 0); return 0; }}\n"
        )
    };
    // Alone in its section, and beside another pointer.
    for beside in ["", "extern int enabled;\n__attribute__((section(\".data\"))) int *before = &enabled;\n"] {
        let lib = format!("{beside}int get(void) {{ return 1; }}\n");
        let edited = format!(
            "__attribute__((weak, visibility(\"hidden\"), section(\".data\"))) void *check = 0;\n{}",
            lib.replace("return 1", "return 2")
        );
        for (flags, target) in [
            // A symbolic relocation, and a relative one.
            (&["-pie"][..], "environ"),
            (&["-pie", "-fuse-ld=lld", "-Wl,--no-apply-dynamic-relocs"], "enabled"),
        ] {
            let sources = [("lib", lib.as_str()), ("main", &main(target))];
            let (log, relinked, cold) = relink_and_compare("weaknull", (flags, "-fPIE"), &sources, ("lib", &edited));
            assert_eq!(cold, ("exit 0".to_string(), "get=2 check=0\n".to_string()), "cold link");
            assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
        }
    }
}

/// A static PIE relocates itself before it has thread-locals, so a GNU link
/// reads those it exports by constants. A patch asked the loader for them, in
/// records that crashed the program's startup.
#[test]
fn a_static_pie_that_exports_thread_locals_reads_them_by_constants() {
    let sources = [
        ("main", "#include <stdio.h>\nint get(void);\nint main(void) { printf(\"get=%d\\n\", get()); return 0; }\n"),
        ("lib", "extern __thread int w;\nint get(void) { return w + 1; }\n"),
        ("var", "__thread int w = 5;\n"),
    ];
    for access in ["initial-exec", "global-dynamic"] {
        let edited = format!(
            "extern __thread int w __attribute__((tls_model(\"{access}\")));\n\
             int get(void) {{ return w > 90 ? w / 3 : w * 7 + 3; }}\n"
        );
        let flags = &["-static-pie", "-Wl,--export-dynamic"];
        let (log, relinked, cold) = relink_and_compare("staticpietls", (flags, "-fPIC"), &sources, ("lib", &edited));
        assert_eq!(cold, ("exit 0".to_string(), "get=38\n".to_string()), "cold link");
        assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
        assert!(log.contains("replace-link"), "expected a patch:\n{log}");
    }
}

/// A link that collects unused sections leaves out every copy of a weak
/// function that nothing calls. An edit that calls it then gets the first one
/// loaded, also where that is an inline function's and the edited object's is
/// not. The patch took the inline copy for one that had lost to another's.
#[test]
fn a_first_call_binds_to_an_earlier_collected_inline_copy() {
    let main =
        "#include <stdio.h>\nint a(void); int z(void);\nint main(void) { printf(\"%d %d\\n\", a(), z()); return 0; }\n";
    // As a C++ compiler emits an inline function: in a COMDAT group.
    let first = "__attribute__((weak, section(\".text.n,\\\"axG\\\",@progbits,n,comdat#\"))) int n(void) { return 1; }\nint a(void) { return 5; }\n";
    let last = |z: &str| format!("__attribute__((weak)) int n(void) {{ return 2; }}\nint z(void) {{ return {z}; }}\n");
    let (before, edited) = (last("6"), last("7 + n() * 10"));
    for mode in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        for (sources, output) in [
            ([("main", main), ("a", first), ("z", before.as_str())], "5 17\n"),
            ([("main", main), ("z", before.as_str()), ("a", first)], "5 27\n"),
        ] {
            let flags = &["-pie", "-Wl,--gc-sections", mode];
            let (log, relinked, cold) = relink_and_compare("collectedcopy", (flags, "-fPIE"), &sources, ("z", &edited));
            assert_eq!(cold, ("exit 0".to_string(), output.to_string()), "cold link");
            assert_eq!(relinked, cold, "the relinked program differs from the cold link; relink log:\n{log}");
            assert!(log.contains("replace-link"), "expected a patch:\n{log}");
        }
    }
}

/// An unused weak definition keeps out an archive member that defines the name
/// too, although the link collects it. Once an edit takes it away, an unused
/// function's reference to the name loads that member, with its constructor.
#[test]
fn a_collected_definition_that_goes_lets_an_archive_member_in() {
    let cflags = ["-O1", "-fPIE", "-ffunction-sections", "-fdata-sections"];
    for mode in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        let dir = scratch("collectedgoes");
        let object = |name: &str, source: &str| compile(&dir, name, source, &cflags);
        let main = object(
            "main",
            "#include <stdio.h>\nint z(void); int m(void);\nint main(void) { printf(\"%d %d\\n\", z(), m()); return 0; }\n",
        );
        let edited = object("z", "__attribute__((weak)) int n = 4;\nint z(void) { return 1; }\n");
        let user = object("m", "extern int n;\nint m(void) { return 3; }\nint unused(void) { return n; }\n");
        let member = object(
            "n",
            "#include <stdio.h>\nint n = 9;\n__attribute__((constructor)) static void loaded(void) { puts(\"loaded\"); }\n",
        );
        let archive = dir.join("libm.a");
        Command::new("ar").arg("rcsD").arg(&archive).args([&user, &member]).checked_output();
        let inputs = [main.as_path(), &edited, &archive];
        let (exe, fresh) = (dir.join("out"), dir.join("cold"));
        let flags = ["-pie", "-Wl,--gc-sections", mode];
        link(&dir, &flags, &inputs, &exe, true);
        assert_eq!(run(&exe), ("exit 0".to_string(), "1 3\n".to_string()));
        object("z", "int z(void) { return 2; }\n");
        let log = link(&dir, &flags, &inputs, &exe, true);
        link(&dir, &flags, &inputs, &fresh, false);
        assert_eq!(run(&fresh), ("exit 0".to_string(), "loaded\n2 3\n".to_string()), "cold link");
        assert_eq!(run(&exe), run(&fresh), "the relinked program differs from the cold link; relink log:\n{log}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// As above, for each kind of input that can define the name: an archive's
/// member that the link loads anyway, but later, or one that it did not load,
/// an object that is loaded when asked, and a library that is needed only
/// then. Where none does, the edit is patched, and in an LLD link also where
/// the member brings nothing that runs.
#[test]
fn a_collected_definition_that_goes_matters_if_another_input_has_the_name() {
    let init = |name: &str| {
        format!("#include <stdio.h>\n__attribute__((constructor)) static void loaded(void) {{ puts(\"{name}\"); }}\n")
    };
    let modes = ["-fuse-ld=bfd", "-fuse-ld=lld"];
    for (mode, provider) in
        modes.iter().flat_map(|mode| ["none", "member", "unloaded", "lazy", "library"].map(|p| (*mode, p)))
    {
        let dir = scratch(&format!("lostname{provider}"));
        let object = |name: &str, source: &str| compile(&dir, name, source, &["-O1", "-fPIC", "-ffunction-sections"]);
        let main = object(
            "main",
            "#include <stdio.h>\nint z(void), j(void);\nextern int n;\nint unused(void) { return n; }\n\
             int main(void) { printf(\"%d %d\\n\", z(), j()); return 0; }\n",
        );
        let edited = object("z", "__attribute__((weak)) int n = 4;\nint z(void) { return 1; }\n");
        let has = |name: &str| format!("int n = 9;\nint p(void) {{ return 3; }}\n{}", init(name));
        let member = object("n", &if provider == "member" { has("n") } else { "int p(void) { return 3; }\n".into() });
        let caller = object("j", &format!("int p(void);\nint j(void) {{ return p() + 1; }}\n{}", init("j")));
        let archive = dir.join("libm.a");
        let more = object("more", if provider == "unloaded" { "int n = 9;\n" } else { "int other = 9;\n" });
        Command::new("ar").arg("rcsD").arg(&archive).args([&member, &caller, &more]).checked_output();
        let (lazy, library) = (object("lazy", &has("lazy").replace("p(", "q(")), dir.join("libn.so"));
        Command::new("gcc").args(["-shared", "-o"]).args([&library, &lazy]).arg("-Wl,-soname,libn.so").checked_output();
        let around = match provider {
            "lazy" => ["-Wl,--start-lib", lazy.to_str().unwrap(), "-Wl,--end-lib"],
            "library" => ["-Wl,--as-needed", library.to_str().unwrap(), "-Wl,--no-as-needed"],
            _ => ["-Wl,--as-needed"; 3],
        };
        let mut inputs = vec![main.as_path(), &edited, &archive];
        inputs.extend(around.iter().map(Path::new));
        let (exe, fresh) = (dir.join("out"), dir.join("cold"));
        let flags = ["-pie", "-Wl,--gc-sections,-rpath,$ORIGIN", mode];
        link(&dir, &flags, &inputs, &exe, true);
        object("z", "int z(void) { return 2; }\n");
        let log = link(&dir, &flags, &inputs, &exe, true);
        link(&dir, &flags, &inputs, &fresh, false);
        assert_eq!(run(&exe), run(&fresh), "{mode} {provider}: the relinked program differs\n{log}");
        let patched = provider == "none" || (mode, provider) == ("-fuse-ld=lld", "unloaded");
        assert!(!patched || log.contains("replace-link"), "{mode} {provider}: a full link\n{log}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Where the options let a reference stay undefined, a full link writes zero
/// for a position-dependent executable's pointer to the name, and keeps the
/// slot of a call or of a GOT load only while an object has one. The loader
/// does not start a program with any other relocation against such a name.
#[test]
fn a_name_that_no_library_provides_is_bound_as_a_full_link_binds_it() {
    let main =
        "#include <stdio.h>\nint k(int); int l(void);\nint main(void) { printf(\"%d %d\\n\", k(1), l()); return 0; }\n";
    let other = "int l(void) { return 5; }\n";
    let pointer = "extern char gone[]; char *volatile q = gone;\nint k(int a) { return q ? 7 : a; }\n";
    let pad = |source: &str| format!("{source}int pad(void) {{ return 1; }}\n");
    let address = "extern char gone[];\nint k(int a) { return a < 0 ? (int)(long)gone : a; }\n";
    let call = "int gone(int);\nint k(int a) { return a < 0 ? gone(a) : a; }\n";
    for mode in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        for (pie, cflag, before, edited) in [
            ("-no-pie", "-fno-pie", pointer, pad(pointer)),
            ("-no-pie", "-fno-pie", call, pad(pointer)),
            ("-pie", "-fPIC", address, pad(call)),
        ] {
            for policy in ["-Wl,--unresolved-symbols=ignore-all", "-Wl,-z,undefs"] {
                let flags = &[pie, "-Wl,-z,lazy", policy, mode];
                let sources = [("main", main), ("k", before), ("l", other)];
                let (log, relinked, cold) = relink_and_compare("unprovided", (flags, cflag), &sources, ("k", &edited));
                assert_eq!(cold, ("exit 0".to_string(), "1 5\n".to_string()), "cold link");
                assert_eq!(relinked, cold, "{flags:?}: the relinked program differs from the cold link; log:\n{log}");
                // An object that does not use the name is patched still.
                // (The first program reads the name's GOT slot: it does not start.)
                if pie == "-pie" {
                    continue;
                }
                let edit = pad(other).replace('5', "6");
                let (log, relinked, _) = relink_and_compare("provided", (flags, cflag), &sources, ("l", &edit));
                assert_eq!(relinked, ("exit 0".to_string(), "1 6\n".to_string()), "relink log:\n{log}");
                assert!(log.contains("replace-link"), "expected a patch:\n{log}");
            }
        }
    }
}

/// A position-dependent executable's pointer to a weak name that nothing
/// defines is zero, whatever the program is loaded with.
#[test]
fn a_position_dependent_pointer_to_a_weak_undefined_name_stays_zero() {
    let cflags = ["-O1", "-fno-pie", "-ffunction-sections", "-fdata-sections"];
    for mode in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        let dir = scratch("weakpointer-image");
        let object = |name: &str, source: &str| compile(&dir, name, source, &cflags);
        let main =
            object("main", "#include <stdio.h>\nint k(void);\nint main(void) { printf(\"%d\\n\", k()); return 0; }\n");
        let used = "extern int hook(void) __attribute__((weak));\n";
        let edited = object("k", &format!("{used}int k(void) {{ return hook ? 1 : 0; }}\n"));
        let library = dir.join("libhook.so");
        let hook = compile(&dir, "hook", "int hook(void) { return 3; }\n", &["-fPIC"]);
        Command::new("gcc").args(["-shared", "-o"]).arg(&library).arg(&hook).checked_output();
        let (exe, fresh) = (dir.join("out"), dir.join("cold"));
        let flags = ["-no-pie", mode];
        link(&dir, &flags, &[&main, &edited], &exe, true);
        object("k", &format!("{used}int (*volatile q)(void) = hook;\nint k(void) {{ return q ? 7 : 2; }}\n"));
        let log = link(&dir, &flags, &[&main, &edited], &exe, true);
        link(&dir, &flags, &[&main, &edited], &fresh, false);
        for program in [&fresh, &exe] {
            let output = Command::new(program).env("LD_PRELOAD", &library).checked_output();
            assert_eq!(output.stdout, b"2\n", "{}; relink log:\n{log}", program.display());
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// An object loses its weak `value`, and two others gain one in the same edit: the first in the link's order counts,
/// whether the link collects sections or not.
#[test]
fn of_two_new_weak_definitions_the_first_in_the_link_counts() {
    let dir = scratch("two-new-weak");
    bald_as(&bald_bin(&dir), "ld.bfd");
    let cflags = ["-O1", "-fPIE", "-ffunction-sections"];
    let main = |own: &str, calls: &str| {
        format!(
            "#include <stdio.h>\nint held(int), value(int), last(int), user(int);\n{own}\n\
             int main(void) {{ printf(\"%d\\n\", held(1) + user(0) + last(0){calls}); return 0; }}\n"
        )
    };
    let weak = |more: u32| format!("__attribute__((weak)) int value(int a) {{ return a + {more}; }}\n");
    let (held, last) = ("int held(int a) { return a; }\n", "int last(int a) { return a; }\n");
    for flags in [&["-fuse-ld=bfd"][..], &["-O1"], &["-fuse-ld=bfd", "-Wl,--gc-sections"]] {
        let user = compile(&dir, "user", "int value(int);\nint user(int a) { return value(a); }\n", &cflags);
        let objects = |main: &str, second: &str, third: &str| {
            [("main", main), ("behind", second), ("last", third)].map(|(name, text)| compile(&dir, name, text, &cflags))
        };
        let exe = dir.join("out");
        let _ = std::fs::remove_file(&exe);
        let [first, second, third] = objects(&main("", " + value(0)"), held, &format!("{last}{}", weak(0)));
        let inputs = [&*first, &*user, &*second, &*third];
        link(&dir, flags, &inputs, &exe, true);
        assert_eq!(run(&exe).1, "1\n", "{flags:?}");
        objects(&main(&weak(10), ""), &format!("{held}{}", weak(200)), last);
        let log = link(&dir, flags, &inputs, &exe, true);
        let fresh = dir.join("fresh");
        link(&dir, flags, &inputs, &fresh, false);
        assert_eq!(run(&fresh).1, "11\n", "{flags:?}: the fresh link");
        assert_eq!(run(&exe).1, "11\n", "{flags:?}: the relink\n{log}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
