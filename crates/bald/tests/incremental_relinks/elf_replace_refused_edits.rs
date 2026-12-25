#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Edits that a patch must leave to a full link, to refuse or to place.
use crate::support::gnu_dir;
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::{Command, Output};

const MAIN: &str = "#include <stdio.h>\nint value(void);\nint other(void);\n\
    int main(void) { printf(\"%d\\n\", value() + other()); return 0; }\n";
/// Its uses keep every import of the image while `value.c` changes.
const OTHER: &str = "extern __thread int counter;\nextern int plain;\nint other(void) { return counter + plain; }\n";
const SHARED: &str = "__thread int counter = 1;\nint plain = 2;\n";

fn gcc(dir: &Path, args: &[&str]) -> Output {
    Command::new("gcc")
        .current_dir(dir)
        .env("LC_ALL", "C")
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .args(args)
        .output()
        .unwrap()
}

fn compile(dir: &Path, name: &str, text: &str) {
    std::fs::write(dir.join(name), text).unwrap();
    let output = gcc(dir, &["-O1", "-fPIE", "-c", name]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

fn refused(edit: &str, expected: &str) {
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    compile(dir, "main.c", MAIN);
    compile(dir, "other.c", OTHER);
    compile(dir, "fixed.c", "__asm__(\".globl fixed\\n.set fixed, 0x1234\");\n__thread int mine = 3;\n");
    std::fs::write(dir.join("shared.c"), SHARED).unwrap();
    assert!(gcc(dir, &["-shared", "-fPIC", "shared.c", "-o", "libshared.so"]).status.success());
    let bin = format!("-B{}", dir.display());
    let link = || {
        let inputs = ["-pie", &bin, "-fuse-ld=bfd", "main.o", "other.o", "value.o", "fixed.o", "./libshared.so"];
        gcc(dir, &[&inputs[..], &["-Wl,--incremental", "-o", "out"]].concat())
    };
    compile(dir, "value.c", "int value(void) { return 4; }\n");
    let first = link();
    assert!(first.status.success(), "{}", String::from_utf8_lossy(&first.stderr));
    // An ordinary edit first, so that the next one finds the image patchable.
    compile(dir, "value.c", "int value(void) { volatile int x = 5; return x; }\n");
    assert!(link().status.success());
    compile(dir, "value.c", edit);
    let output = link();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains(expected), "{edit}\n{stderr}");
}

#[test]
fn a_patch_refuses_what_a_full_link_refuses() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    std::thread::scope(|scope| {
        scope.spawn(|| {
            refused(
                "extern char fixed[] __attribute__((visibility(\"default\")));\n\
                 int value(void) { return (int)(long)fixed; }\n",
                "cannot refer to absolute symbol `fixed`",
            );
        });
        scope.spawn(|| {
            refused("extern int counter;\nint value(void) { return counter; }\n", "counter: TLS definition in");
        });
        scope.spawn(|| {
            refused("extern __thread int plain;\nint value(void) { return plain; }\n", "plain: TLS reference in");
        });
        scope.spawn(|| {
            let weak = "__attribute__((weak)) int mine(void) { return 1; }\nint value(void) { return 6; }\n";
            refused(weak, "mine: TLS definition in");
        });
    });
}

/// The second strong definition of a name is an error, also where nothing uses it and the link collects it. A patch
/// lays out no such section and used to accept the edit, if a patch had laid out the object with the first definition
/// or if one edit adds both.
#[test]
fn a_second_definition_that_the_link_collects_is_refused() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let other = |room: &str, more: &str| {
        format!("int unused(void) {{ return 9; }}\nint other(void) {{ volatile int x = 2; {room} return x; }}\n{more}")
    };
    let value = |more: &str| format!("int value(void) {{ volatile int x = 1; return x; }}\n{more}");
    let grown = "if (x > 9) x += x * 3; if (x < -70) x -= x % 7;";
    let twice = "int twice(void) { return 4; }\n";
    let (unedited, before) = (value(""), [other("", ""), other(grown, "")]);
    for linker in ["bfd", "lld"] {
        for (name, other, value) in [
            ("unused", other(grown, ""), value("int unused(void) { return 4; }\n")),
            ("twice", other(grown, twice), value(twice)),
        ] {
            let temp = gnu_dir();
            let dir = temp.path();
            bald_as(dir, &format!("ld.{linker}"));
            let compile = |name: &str, text: &str| {
                std::fs::write(dir.join(name), text).unwrap();
                assert!(gcc(dir, &["-O1", "-fPIE", "-ffunction-sections", "-c", name]).status.success());
            };
            let (bin, linker) = (format!("-B{}", dir.display()), format!("-fuse-ld={linker}"));
            let link = || {
                let inputs = ["-pie", &bin, &linker, "-Wl,--gc-sections,--incremental,--no-fork,--stats"];
                gcc(dir, &[&inputs[..], &["main.o", "other.o", "value.o", "-o", "out"]].concat())
            };
            compile("main.c", MAIN);
            compile("value.c", &unedited);
            for first in &before {
                compile("other.c", first);
                assert!(link().status.success());
            }
            compile("other.c", &other);
            compile("value.c", &value);
            let output = link();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{linker}: a second definition of `{name}` was accepted\n{stderr}");
            assert!(stderr.contains(name), "{linker}: {stderr}");
        }
    }
}

/// Nothing defines a name, and only code that the link collects or `-u` refers to it strongly. That is no error until an
/// edit adds a weak reference in code that the link keeps.
#[test]
fn a_weak_reference_beside_a_collected_strong_one_is_refused() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let collected = "int absent(void);\nint unused(void) { return absent(); }\n";
    let cases =
        [("lld", "--gc-sections", collected, "undefined symbol"), ("bfd", "-u,absent", "", "undefined reference")];
    for (linker, option, unused, error) in cases {
        let temp = gnu_dir();
        let dir = temp.path();
        bald_as(dir, &format!("ld.{linker}"));
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            assert!(gcc(dir, &["-O1", "-fPIE", "-ffunction-sections", "-c", name]).status.success());
        };
        let bin = format!("-B{}", dir.display());
        let link = || {
            let options = format!("-Wl,{option},--incremental,--no-fork,--stats");
            let inputs = ["-pie", &bin, &format!("-fuse-ld={linker}"), &options];
            gcc(dir, &[&inputs[..], &["main.o", "other.o", "value.o", "-o", "out"]].concat())
        };
        compile("main.c", MAIN);
        compile("other.c", &format!("{unused}int other(void) {{ return 3; }}\n"));
        for body in ["1", "2"] {
            compile("value.c", &format!("int value(void) {{ volatile int x = {body}; return x; }}\n"));
            let output = link();
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        }
        compile(
            "value.c",
            "__attribute__((weak)) int absent(void);\nint value(void) { return absent ? absent() : 3; }\n",
        );
        let output = link();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains(error), "{linker}\n{stderr}");
    }
}

/// As ld.lld, a link fails if nothing defines a name that its version script lists, also if it had collected the
/// definition that goes.
#[test]
fn a_collected_definition_that_the_version_script_lists_has_to_stay() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.lld");
    let compile = |name: &str, text: &str| {
        std::fs::write(dir.join(name), text).unwrap();
        assert!(gcc(dir, &["-O1", "-fPIE", "-ffunction-sections", "-c", name]).status.success());
    };
    let bin = format!("-B{}", dir.display());
    let link = || {
        let options = "-Wl,--gc-sections,--version-script=versions,--incremental,--no-fork,--stats";
        let inputs = ["-pie", &bin, "-fuse-ld=lld", options, "main.o", "other.o", "value.o"];
        gcc(dir, &[&inputs[..], &["-o", "out"]].concat())
    };
    std::fs::write(dir.join("versions"), "V1 { global: listed; };\n").unwrap();
    compile("main.c", MAIN);
    compile("other.c", "int other(void) { return 3; }\n");
    let value = |body: u32, more: &str| format!("int value(void) {{ volatile int x = {body}; return x; }}\n{more}\n");
    for body in [1, 2] {
        compile("value.c", &value(body, "int listed(void) { return 1; }"));
        let output = link();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    }
    compile("value.c", &value(3, "int renamed(void) { return 1; }"));
    let output = link();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("symbol not defined"), "{stderr}");
}

/// A plain weak definition wins over a COMDAT copy that a later object has,
/// whose group the image holds all the same. Without the weak one, that copy
/// is the definition: nothing may be left at the address of the old one.
#[test]
fn a_comdat_copy_the_image_holds_replaces_a_weak_definition_that_goes() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    compile(dir, "main.c", MAIN);
    let copy = "__asm__(\".section .text.other,\\\"axG\\\",@progbits,other,comdat\\n.weak other\\n\
        .type other,@function\\nother: movl $7,%eax\\nret\\n.size other,.-other\\n.previous\");\n";
    compile(dir, "copy.c", copy);
    let bin = format!("-B{}", dir.display());
    let run = |expected: &str| {
        let inputs = ["-pie", &bin, "-fuse-ld=bfd", "main.o", "value.o", "copy.o", "-Wl,--incremental", "-o", "out"];
        let output = gcc(dir, &inputs);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let output = Command::new(dir.join("out")).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&output.stdout), expected, "{:?}", output.status);
    };
    let value = "int value(void) { volatile int x = 4; return x; }\n";
    compile(dir, "value.c", &format!("{value}__attribute__((weak)) int other(void) {{ return 1; }}\n"));
    run("5\n");
    compile(dir, "value.c", value);
    run("11\n");
}

/// The loader finds `.interp` by a program header, which a patch adds none of.
#[test]
fn a_shared_library_that_gains_or_loses_an_interpreter_links_in_full() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    compile(dir, "main.c", "int value(void);\nint total(void) { return value() + 1; }\n");
    let bin = format!("-B{}", dir.display());
    let interpreted = || {
        let inputs = ["-shared", &bin, "-fuse-ld=bfd", "main.o", "value.o", "-Wl,--incremental", "-o", "out.so"];
        let output = gcc(dir, &inputs);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let elf = std::fs::read(dir.join("out.so")).unwrap();
        let count = usize::from(u16::from_le_bytes(elf[56..58].try_into().unwrap()));
        let header = elf[64..].chunks(56).take(count).find(|header| header[0] == 3)?;
        let field = |at: usize| usize::try_from(u64::from_le_bytes(header[at..at + 8].try_into().unwrap())).unwrap();
        Some(String::from_utf8_lossy(&elf[field(8)..][..field(32)]).into_owned())
    };
    let value = "int value(void) { volatile int x = 4; return x; }\n";
    let with =
        |path: &str| format!("{value}const char interp[] __attribute__((section(\".interp\"), used)) = \"{path}\";\n");
    compile(dir, "value.c", value);
    assert_eq!(interpreted(), None);
    for path in ["/lib64/ld-linux-x86-64.so.2", "/lib/ld.so"] {
        compile(dir, "value.c", &with(path));
        assert_eq!(interpreted(), Some(format!("{path}\0")));
    }
    compile(dir, "value.c", value);
    assert_eq!(interpreted(), None);
}

/// Neither an unchanged link nor a patch may drop what the user asked to read.
#[test]
fn relinks_repeat_the_reports_on_relative_relocations_and_isa_levels() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    std::thread::scope(|scope| {
        for (option, expected) in
            [("report-relative-reloc", "R_X86_64_RELATIVE"), ("isa-level-report=all", "x86 ISA needed")]
        {
            scope.spawn(move || {
                let temp = gnu_dir();
                let dir = temp.path();
                bald_as(dir, "ld.bfd");
                let note = "__asm__(\".section .note.gnu.property,\\\"a\\\",@note\\n.p2align 3\\n\
                    .long 4,16,5\\n.asciz \\\"GNU\\\"\\n.long 0xc0008002,4,1,0\\n.previous\");\n";
                compile(
                    dir,
                    "main.c",
                    "extern int value(void);\nint (*pointer)(void) = value;\nint main(void) { return pointer(); }\n",
                );
                let bin = format!("-B{}", dir.display());
                for body in ["return 0;", "return 0;", "volatile int x = 0; return x;"] {
                    compile(dir, "value.c", &format!("{note}int value(void) {{ {body} }}\n"));
                    let flag = format!("-Wl,--incremental,-z,{option}");
                    let output = gcc(dir, &["-pie", &bin, "-fuse-ld=bfd", "main.o", "value.o", &flag, "-o", "out"]);
                    let stderr = String::from_utf8_lossy(&output.stderr);
                    assert!(output.status.success() && stderr.contains(expected), "{option} {body}\n{stderr}");
                }
            });
        }
    });
}

/// One object reads a library's variable by its offset and by a call, as
/// `ld -r` of `-fPIE` and `-fPIC` code does. The slot of the offset is not
/// what the call takes.
#[test]
fn an_edit_with_both_kinds_of_access_to_a_librarys_thread_local_runs() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    compile(dir, "main.c", MAIN);
    compile(dir, "other.c", OTHER);
    std::fs::write(dir.join("shared.c"), SHARED).unwrap();
    assert!(gcc(dir, &["-shared", "-fPIC", "shared.c", "-o", "libshared.so"]).status.success());
    let bin = format!("-B{}", dir.display());
    let run = |value: &str| {
        let text = format!(
            "extern __thread int counter;\nextern __thread int same __asm__(\"counter\") \
             __attribute__((tls_model(\"initial-exec\")));\nint value(void) {{ {value} }}\n"
        );
        std::fs::write(dir.join("value.c"), text).unwrap();
        assert!(gcc(dir, &["-O1", "-fPIC", "-c", "value.c"]).status.success());
        let inputs = ["-pie", &bin, "-fuse-ld=bfd", "main.o", "other.o", "value.o", "./libshared.so"];
        let output = gcc(dir, &[&inputs[..], &["-Wl,--incremental", "-o", "out"]].concat());
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let output = Command::new(dir.join("out")).current_dir(dir).output().unwrap();
        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    assert_eq!(run("return same + 4;"), "8\n");
    assert_eq!(run("volatile int x = same; return x + 5;"), "9\n");
    assert_eq!(run("volatile int x = same; return x + counter + 6;"), "11\n");
}

/// `ld.lld` gives an ordinary reference to a thread-local its offset in the
/// template, where GNU ld gives its address there.
#[test]
fn an_edit_with_the_address_of_a_thread_local_holds_what_a_full_link_gives() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.lld");
    compile(dir, "main.c", MAIN);
    compile(dir, "other.c", "__thread int first = 1, mine = 2;\nint other(void) { return first + mine; }\n");
    let bin = format!("-B{}", dir.display());
    let run = |held: &str| {
        let text = format!(
            "extern long held;\n__asm__(\".data\\n.balign 8\\nheld: .quad {held}\\n.type mine,@tls_object\\n.text\");\n\
             int value(void) {{ return held; }}\n"
        );
        compile(dir, "value.c", &text);
        let link = |more: &[&str], out: &str| {
            let inputs = ["-no-pie", &bin, "-fuse-ld=lld", "main.o", "other.o", "value.o", "-o", out];
            let output = gcc(dir, &[&inputs[..], more].concat());
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            Command::new(dir.join(out)).output().unwrap().stdout
        };
        let patched = link(&["-Wl,--incremental"], "out");
        assert_eq!(patched, link(&[], "fresh"), "{held}");
        String::from_utf8_lossy(&patched).into_owned()
    };
    assert_eq!(run("5"), "8\n");
    assert_eq!(run("6"), "9\n");
    assert!(run("mine").trim().parse::<u32>().unwrap() < 64);
}

/// Links `objects` as `linker` after each version of `value.c`, which fits in the image each time. The last link has to
/// report `expected`, as a full link does.
fn refused_after(linker: &str, objects: &[&str], versions: &[&str], expected: &str, dir: &Path) {
    let bin = format!("-B{}", dir.display());
    let name = format!("-fuse-ld={}", linker.trim_start_matches("ld."));
    let link = |more: &[&str], out: &str| {
        gcc(dir, &[&["-pie", &bin, &name, "-Wl,--hash-style=gnu"], objects, more, &["-o", out]].concat())
    };
    for (i, version) in versions.iter().enumerate() {
        compile(dir, "value.c", version);
        let output = link(&["-Wl,--incremental"], "out");
        let stderr = String::from_utf8_lossy(&output.stderr);
        if i + 1 < versions.len() {
            assert!(output.status.success(), "{version}\n{stderr}");
        } else {
            let fresh = link(&[], "fresh");
            assert!(String::from_utf8_lossy(&fresh.stderr).contains(expected));
            assert!(!output.status.success() && stderr.contains(expected), "{version}\n{stderr}");
        }
    }
}

/// ld.lld lists a name that only a dropped copy of a function refers to with the names that the loader looks up. The
/// edit takes the first copy away, and nothing defines what the other one calls.
#[test]
fn a_name_that_only_a_dropped_copy_uses_is_no_import() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.lld");
    let copy = |body: &str| {
        format!(
            "__asm__(\".section .text.same,\\\"axG\\\",@progbits,same,comdat\\n.weak same\\n\"\n\
             \".type same,@function\\nsame: {body}ret\\n.size same,.-same\\n.text\");\nvoid same(void);\n"
        )
    };
    compile(dir, "main.c", MAIN);
    compile(dir, "other.c", &format!("{}int other(void) {{ return 1; }}\n", copy("call gone@PLT\\n")));
    let with = |what: &str| format!("{what}int value(void) {{ same(); return 4; }}\n");
    let versions = [with(&copy("")), with(&copy("nop\\n")), with("void same(void);\n")];
    let versions: Vec<&str> = versions.iter().map(String::as_str).collect();
    refused_after("ld.lld", &["main.o", "value.o", "other.o"], &versions, "undefined symbol: gone", dir);
}

/// An object can name what a library defines and not use it, as every one with <iostream> does. Its edits stay patches
/// while the library defines the name, and the program still runs.
#[test]
fn an_import_that_an_object_names_and_never_uses_stays_with_the_edit() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.lld");
    let library = |name: &str| {
        std::fs::write(dir.join("shared.c"), format!("int {name}(void) {{ return 2; }}\nint more = 1;\n")).unwrap();
        assert!(gcc(dir, &["-shared", "-fPIC", "shared.c", "-o", "libshared.so"]).status.success());
    };
    library("offered");
    compile(dir, "main.c", MAIN);
    compile(dir, "other.c", "int other(void) { return 1; }\n");
    let link = |more: &[&str], out: &str| {
        let bin = format!("-B{}", dir.display());
        let inputs = ["main.o", "value.o", "other.o", "./libshared.so", "-o", out];
        gcc(dir, &[&["-pie", &bin, "-fuse-ld=lld"], more, &inputs].concat())
    };
    let value = |calls: usize| {
        let calls = "count++; ".repeat(calls);
        format!("__asm__(\".globl offered\");\nstatic volatile int count;\nint value(void) {{ {calls}return 4; }}\n")
    };
    for calls in [1, 9, 40] {
        compile(dir, "value.c", &value(calls));
        let output = link(&["-Wl,--incremental,--stats"], "out");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{calls}\n{stderr}");
        assert_eq!(stderr.contains("incremental re-place: 1 objects"), calls > 1, "{calls}\n{stderr}");
        let run = Command::new(dir.join("out")).current_dir(dir).output().unwrap();
        assert_eq!(run.stdout, b"5\n", "{calls}");
    }
    // Once the library does not, only a full link can tell what becomes of the name.
    library("renamed");
    compile(dir, "value.c", &value(80));
    let output = link(&["-Wl,--incremental,--stats"], "out");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !stderr.contains("incremental re-place: "), "{stderr}");
}

/// GNU ld takes a library given under `--as-needed` only if an object ahead of it asks for one of its names. An object
/// behind the library still does after the edit, which does not count.
#[test]
fn a_library_goes_with_the_last_reference_ahead_of_it() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    std::fs::write(dir.join("shared.c"), "int offered(void) { return 2; }\n").unwrap();
    assert!(gcc(dir, &["-shared", "-fPIC", "shared.c", "-o", "libshared.so"]).status.success());
    compile(dir, "main.c", MAIN);
    compile(dir, "other.c", "int offered(void);\nint other(void) { return offered(); }\n");
    let versions = [
        "int offered(void);\nint value(void) { return offered(); }\n",
        "int offered(void);\nint value(void) { return offered() + 1; }\n",
        "int value(void) { return 3; }\n",
    ];
    let objects = ["main.o", "value.o", "-Wl,--as-needed", "./libshared.so", "-Wl,--no-as-needed", "other.o"];
    refused_after("ld.bfd", &objects, &versions, "offered", dir);
}

/// A linker script can ask for a library under `AS_NEEDED` though the command line does not say `--as-needed`.
#[test]
fn a_library_that_a_script_names_as_needed_goes_with_the_last_reference_ahead_of_it() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    std::fs::write(dir.join("shared.c"), "int offered(void) { return 2; }\n").unwrap();
    assert!(gcc(dir, &["-shared", "-fPIC", "shared.c", "-o", "libshared.so.1"]).status.success());
    std::fs::write(dir.join("libshared.so"), "INPUT ( AS_NEEDED ( libshared.so.1 ) )\n").unwrap();
    compile(dir, "main.c", MAIN);
    compile(dir, "other.c", "int offered(void);\nint other(void) { return offered(); }\n");
    let versions = [
        "int offered(void);\nint value(void) { return offered(); }\n",
        "int offered(void);\nint value(void) { return offered() + 1; }\n",
        "int value(void) { return 3; }\n",
    ];
    let objects = ["main.o", "value.o", "-Wl,--no-as-needed", "-L.", "-lshared", "other.o"];
    refused_after("ld.bfd", &objects, &versions, "offered", dir);
}

/// Each case gives the libraries and objects in order, and what the edited objects say before and after. The edit makes
/// `value.o` ask for `offered`, which `libone.so` is the first to define: the full link takes that library.
#[test]
fn a_new_reference_takes_the_first_library_that_defines_the_name() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let asks = |value: u32| format!("int offered(void);\nint other(void) {{ return offered() + {value}; }}\n");
    let plain = |value: u32| format!("int more(void);\nint value(void) {{ return more() + {value}; }}\n");
    let both = "int more(void), offered(void);\nint value(void) { return more() + offered(); }\n".to_string();
    // An object behind the library asked for the name already, and is edited too. Another object defines it.
    let behind = (
        vec!["main.o", "value.o", "./libtwo.so", "./libone.so", "other.o", "keep.o"],
        [(plain(1), asks(1)), (plain(2), asks(1)), (both.clone(), asks(2))],
    );
    // An object behind the libraries has the name from the second one, which is taken already.
    let taken = (
        vec!["main.o", "value.o", "./libone.so", "./libtwo.so", "other.o"],
        [(plain(1), asks(1)), (plain(2), asks(1)), (both, asks(1))],
    );
    for (inputs, versions) in [behind, taken] {
        let temp = gnu_dir();
        let dir = temp.path();
        bald_as(dir, "ld.bfd");
        let two = if inputs.contains(&"keep.o") { "" } else { "int offered(void) { return 5; }\n" };
        for (name, text) in [("one", "int offered(void) { return 2; }\n"), ("two", two)] {
            let text = format!("{text}int {}(void) {{ return 1; }}\n", if name == "one" { "spare" } else { "more" });
            std::fs::write(dir.join("shared.c"), text).unwrap();
            assert!(gcc(dir, &["-shared", "-fPIC", "shared.c", "-o", &format!("lib{name}.so")]).status.success());
        }
        compile(dir, "main.c", MAIN);
        compile(dir, "keep.c", "int offered(void) { return 9; }\n");
        let bin = format!("-B{}", dir.display());
        let link = |more: &[&str], out: &str| {
            let options = ["-pie", &bin, "-fuse-ld=bfd", "-Wl,--as-needed", "-o", out];
            let output = gcc(dir, &[&options[..], more, &inputs].concat());
            let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{stderr}");
            let image = std::fs::read(dir.join(out)).unwrap();
            let needs =
                ["libone.so", "libtwo.so"].map(|name| image.windows(name.len()).any(|at| at == name.as_bytes()));
            (needs, stderr)
        };
        for (at, (value, other)) in versions.iter().enumerate() {
            compile(dir, "value.c", value);
            compile(dir, "other.c", other);
            let (patched, stats) = link(&["-Wl,--incremental,--stats"], "out");
            let (fresh, _) = link(&[], "fresh");
            assert_eq!(fresh, [at == 2, true], "the fresh link {at} of {inputs:?}");
            assert_eq!(patched, fresh, "{at} of {inputs:?}\n{stats}");
            assert_eq!(stats.contains("bald: patch-link"), at == 1, "{at} of {inputs:?}\n{stats}");
        }
    }
}

/// To GNU ld an object behind a library given under `--as-needed` does not have it named, and asks the next one that
/// has the name. An edit that asks ahead of the library brings it in, whether the object behind it still asks or not.
#[test]
fn a_library_comes_with_the_first_reference_ahead_of_it() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    for still in [true, false] {
        let temp = gnu_dir();
        let dir = temp.path();
        bald_as(dir, "ld.bfd");
        for (name, text) in [
            ("first", "int offered(void) { return 100; }\n"),
            ("second", "int offered(void) { return 200; }\nint kept(void) { return 0; }\n"),
        ] {
            let source = format!("{name}.c");
            std::fs::write(dir.join(&source), text).unwrap();
            let output = gcc(dir, &["-shared", "-fPIC", &source, "-o", &format!("lib{name}.so")]);
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        }
        compile(dir, "main.c", MAIN);
        let asks = "int offered(void);\nint kept(void);\nint other(void) { return offered() + kept(); }\n";
        compile(dir, "other.c", asks);
        let bin = format!("-B{}", dir.display());
        let link = |more: &[&str], out: &str| {
            let objects = ["main.o", "value.o", "-Wl,--as-needed", "./libfirst.so", "other.o", "./libsecond.so"];
            let output = gcc(dir, &[&["-pie", &bin, "-fuse-ld=bfd"], &objects[..], more, &["-o", out]].concat());
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let output = Command::new(dir.join(out)).current_dir(dir).output().unwrap();
            String::from_utf8(output.stdout).unwrap()
        };
        for (value, expected) in [("1", "201\n"), ("2 + 3 * 7", "223\n")] {
            compile(dir, "value.c", &format!("int value(void) {{ return {value}; }}\n"));
            assert_eq!(link(&["-Wl,--incremental"], "out"), expected);
        }
        compile(dir, "value.c", "int offered(void);\nint value(void) { return offered() + 3; }\n");
        if !still {
            compile(dir, "other.c", "int kept(void);\nint other(void) { return kept(); }\n");
        }
        let expected = if still { "203\n" } else { "103\n" };
        assert_eq!(link(&[], "fresh"), expected);
        assert_eq!(link(&["-Wl,--incremental"], "out"), expected, "the object behind still asks: {still}");
    }
}

/// A script ahead names a library under `AS_NEEDED` that the command line gives again later. A new reference takes it
/// there, not the library between them that the image names.
#[test]
fn a_new_reference_takes_a_library_that_an_earlier_script_names() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    for linker in ["-fuse-ld=bfd", "-O1"] {
        let temp = gnu_dir();
        let dir = temp.path();
        bald_as(dir, "ld.bfd");
        for (name, text) in [
            ("first", "int offered(void) { return 100; }\n"),
            ("second", "int offered(void) { return 200; }\nint kept(void) { return 0; }\n"),
        ] {
            let source = format!("{name}.c");
            std::fs::write(dir.join(&source), text).unwrap();
            let library = format!("lib{name}.so");
            let output = gcc(dir, &["-shared", "-fPIC", &source, "-o", &library, &format!("-Wl,-soname,{library}")]);
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        }
        std::fs::write(dir.join("libscript.so"), "INPUT ( AS_NEEDED ( -lfirst ) )\n").unwrap();
        compile(dir, "main.c", MAIN);
        compile(dir, "other.c", "int other(void) { return 0; }\n");
        let bin = format!("-B{}", dir.display());
        let link = |more: &[&str], out: &str| {
            let objects = ["main.o", "value.o", "other.o", "-L.", "-lscript", "-lsecond", "-Wl,--as-needed", "-lfirst"];
            let options = ["-pie", &bin, linker, "-Wl,-rpath,."];
            let output = gcc(dir, &[&options[..], &objects, more, &["-o", out]].concat());
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let output = Command::new(dir.join(out)).current_dir(dir).output().unwrap();
            String::from_utf8(output.stdout).unwrap()
        };
        for (value, expected) in
            [("kept() + 1", "1\n"), ("kept() + 2 + 3 * 7", "23\n"), ("offered() + kept()", "100\n")]
        {
            compile(
                dir,
                "value.c",
                &format!("int offered(void), kept(void);\nint value(void) {{ return {value}; }}\n"),
            );
            assert_eq!(link(&[], "fresh"), expected, "{linker}: the fresh link of {value}");
            assert_eq!(link(&["-Wl,--incremental"], "out"), expected, "{linker}: the relink of {value}");
        }
    }
}

/// `--exclude-libs` hides what an archive defines. A function that moves into the archive is exported no more, and one
/// that moves out of it is.
#[test]
fn a_function_that_moves_into_an_excluded_archive_is_exported_no_more() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    bald_as(dir, "ld.lld");
    compile(
        dir,
        "main.c",
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\nint kept(int), moves(int);\n\
         int main(void) { printf(\"%d %d\\n\", kept(0) + moves(1), dlsym(RTLD_DEFAULT, \"moves\") != 0); }\n",
    );
    let bin = format!("-B{}", dir.display());
    let moves = "int moves(int a) { return a; }\n";
    let kept = "int kept(int a) { return a; }\n";
    for linker in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        for (own, member, expected) in [(moves, "", "1 1\n"), ("", moves, "1 0\n"), (moves, "", "1 1\n")] {
            compile(dir, "own.c", &format!("int own;\n{own}"));
            compile(dir, "member.c", &format!("{kept}{member}"));
            let _ = std::fs::remove_file(dir.join("libreg.a"));
            assert!(
                Command::new("ar").current_dir(dir).args(["rcs", "libreg.a", "member.o"]).status().unwrap().success()
            );
            for (out, more) in [("fresh", &[][..]), (&linker[1..], &["-Wl,--incremental"])] {
                let objects = ["main.o", "own.o", "libreg.a", "-ldl"];
                let options = ["-pie", "-rdynamic", "-Wl,--exclude-libs=ALL", &bin, linker];
                let output = gcc(dir, &[&options[..], &objects, more, &["-o", out]].concat());
                assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
                let output = Command::new(dir.join(out)).output().unwrap();
                assert_eq!(String::from_utf8(output.stdout).unwrap(), expected, "{linker}: {out}");
            }
        }
    }
}

/// Of a name that an object and a member of an excluded archive both define, GNU ld hides it unless it drops the member's
/// definition with its COMDAT group, and LLD if it takes the member's. The definition that the image has can be the same
/// after an edit that decides that.
#[test]
fn a_function_that_an_excluded_member_also_defines_is_exported_as_in_a_full_link() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    bald_as(dir, "ld.lld");
    compile(
        dir,
        "main.c",
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\nint own(void), kept(void);\n\
         int main(void) { printf(\"%d %d\\n\", own() + kept(), dlsym(RTLD_DEFAULT, \"both\") != 0); }\n",
    );
    let both = |kind: &str| match kind {
        "none" => String::new(),
        "strong" => "__attribute__((section(\".text.both\"))) int both(int a) { return a; }\n".to_owned(),
        "weak" => "__attribute__((weak, section(\".text.both\"))) int both(int a) { return a; }\n".to_owned(),
        // An inline function of C++.
        _ => "__asm__(\".section .text.both,\\\"axG\\\",%progbits,both,comdat; .weak both; .type both,%function; \
              both: .long 0; .size both,.-both; .text\");\n"
            .to_owned(),
    };
    let bin = format!("-B{}", dir.display());
    let link = |(linker, collects): (&str, &str), out: &str, value: usize, more: &[&str]| {
        let objects = ["main.o", "own.o", "libreg.a", "-ldl"];
        let options = ["-pie", "-rdynamic", "-Wl,--exclude-libs=ALL", &bin, linker, collects];
        let output = gcc(dir, &[&options[..], &objects, more, &["-o", out]].concat());
        let stats = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(output.status.success(), "{stats}");
        let output = Command::new(dir.join(out)).output().unwrap();
        let output = String::from_utf8(output.stdout).unwrap();
        (output.strip_prefix(&format!("{value} ")).expect("the program's sum").trim() == "1", stats)
    };
    let place = |value: usize, (own, member): (&str, &str)| {
        // (The size of the code changes as well.)
        let sum = vec!["one"; value].join(" + ");
        compile(dir, "own.c", &format!("int own(void) {{ volatile int one = 1; return {sum}; }}\n{}", both(own)));
        compile(dir, "member.c", &format!("int kept(void) {{ return 0; }}\n{}", both(member)));
        let _ = std::fs::remove_file(dir.join("libreg.a"));
        let output = Command::new("ar").current_dir(dir).args(["rcs", "libreg.a", "member.o"]).status().unwrap();
        assert!(output.success());
    };
    // Whether GNU ld and LLD export the function, before and after.
    for (before, after, gnu, lld) in [
        (("inline", "inline"), ("weak", "inline"), (true, false), (true, true)),
        (("weak", "inline"), ("inline", "inline"), (false, true), (true, true)),
        (("inline", "weak"), ("inline", "inline"), (false, true), (true, true)),
        (("weak", "none"), ("weak", "weak"), (true, false), (true, true)),
        (("weak", "weak"), ("weak", "none"), (false, true), (true, true)),
        (("strong", "none"), ("strong", "weak"), (true, false), (true, true)),
        (("strong", "weak"), ("strong", "none"), (false, true), (true, true)),
        (("none", "inline"), ("inline", "inline"), (false, true), (false, true)),
        (("none", "weak"), ("weak", "weak"), (false, false), (false, true)),
        // The usual case: an inline function in both, and an edit of something else.
        (("inline", "inline"), ("inline", "inline"), (true, true), (true, true)),
    ] {
        for (linker, exported) in [("-fuse-ld=bfd", gnu), ("-fuse-ld=lld", lld)] {
            for collects in ["-Wl,--no-gc-sections", "-Wl,--gc-sections"] {
                let edit = format!("{linker} {collects}: {before:?} to {after:?}");
                let (with, out) = ((linker, collects), &linker[1..]);
                place(1, before);
                // (From a full link, whatever the edits before left.)
                let _ = std::fs::remove_file(dir.join(out));
                assert_eq!(link(with, out, 1, &["-Wl,--incremental"]).0, exported.0, "{edit}");
                place(2, after);
                assert_eq!(link(with, "fresh", 2, &[]).0, exported.1, "{edit}");
                let (patched, stats) = link(with, out, 2, &["-Wl,--incremental,--stats"]);
                assert_eq!(patched, exported.1, "{edit}\n{stats}");
                assert!(before != after || stats.contains("replace-link"), "{edit}\n{stats}");
            }
        }
    }
}

/// GNU ld refuses a hidden definition that a library asks for, unless it collects it. An edit that uses it first is
/// refused as well.
#[test]
fn a_hidden_function_that_a_library_asks_for_is_refused_once_it_is_used() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    std::fs::write(dir.join("asks.c"), "int late(int);\nint asks(int a) { return late(a); }\n").unwrap();
    // (GNU ld's own `-shared` leaves the name undefined.)
    let output = gcc(dir, &["-shared", "-fPIC", "asks.c", "-o", "libasks.so", "-Wl,-soname,libasks.so"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    compile(
        dir,
        "other.c",
        "__attribute__((visibility(\"hidden\"), section(\".text.late\"))) int late(int a) { return a; }\nint other(void) { return 0; }\n",
    );
    compile(dir, "main.c", MAIN);
    let bin = format!("-B{}", dir.display());
    for (value, links) in [("1", true), ("2 + 3 * other()", true), ("late(3)", false)] {
        compile(dir, "value.c", &format!("int late(int), other(void);\nint value(void) {{ return {value}; }}\n"));
        for (out, more) in [("fresh", &[][..]), ("out", &["-Wl,--incremental"])] {
            let objects = ["main.o", "value.o", "other.o", "-Wl,--no-as-needed", "./libasks.so"];
            let options = ["-pie", &bin, "-fuse-ld=bfd", "-Wl,--gc-sections"];
            let output = gcc(dir, &[&options[..], &objects, more, &["-o", out]].concat());
            assert_eq!(output.status.success(), links, "{out}: {value}\n{}", String::from_utf8_lossy(&output.stderr));
        }
    }
}

/// An edit gives a function that the link collects to one object, and the next edit gives it to another one. A full link
/// reports the two definitions.
#[test]
fn a_second_definition_beside_a_collected_one_of_an_earlier_patch_is_refused() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.bfd");
    compile(dir, "main.c", MAIN);
    let twice = "__attribute__((section(\".text.twice\"))) int twice(int a) { return a; }";
    let (value, other) = ("int value(void) { return 1; }\n", "int other(void) { return 2; }\n");
    let bin = format!("-B{}", dir.display());
    let edits = [
        ("value.c", format!("{value}__attribute__((weak)) {twice}\n")),
        ("other.c", format!("{other}{twice}\n")),
        ("value.c", format!("{value}{twice}\n")),
    ];
    compile(dir, "other.c", other);
    for (step, (name, text)) in edits.iter().enumerate() {
        compile(dir, name, text);
        for (out, more) in [("fresh", &[][..]), ("out", &["-Wl,--incremental"])] {
            let options = ["-pie", &bin, "-fuse-ld=bfd", "-Wl,--gc-sections", "main.o", "value.o", "other.o"];
            let output = gcc(dir, &[&options[..], more, &["-o", out]].concat());
            assert_eq!(output.status.success(), step < 2, "{out}: {step}\n{}", String::from_utf8_lossy(&output.stderr));
        }
    }
}
