//! What an edit takes away or uses for the first time, which a relink must
//! show as a full link does: each step is compared with one.
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_elf::elf_harness::driver;
use std::path::Path;
use std::process::{Command, Output};

const MAIN: &str = "#include <stdio.h>\nint f(int); int g(void);\n\
    int main(void) { printf(\"%d %d\\n\", f(3), g()); return 0; }";
/// Link `files`, one named `lazy*.c` as a member of an archive (itself in a thin one for `lazy_nested.c`), apply each of `edits` in turn, and compare what `look`
/// tells of the relinked image and of one linked from nothing.
#[track_caller]
fn compare<T: PartialEq + std::fmt::Debug>(
    (compile, link): (&[&str], &[&str]),
    files: &[(&str, &str)],
    edits: &[(&str, &str)],
    look: impl Fn(&Path, &Output) -> T,
) {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut inputs = Vec::new();
    for (name, source) in files {
        let object = t.obj(name, source, compile);
        let archived = name.starts_with("lazy");
        let input = if archived { t.archive("liblazy.a", &[&object], "rcs") } else { object };
        inputs.push(if *name == "lazy_nested.c" { t.archive("libthin.a", &[&input], "rcsT") } else { input });
    }
    for step in 0..=edits.len() {
        if let Some((name, source)) = step.checked_sub(1).map(|edit| edits[edit]) {
            t.obj(name, source, compile);
        }
        let [relinked, fresh] = ["out", "fresh"].map(|image| {
            let output = driver(&t, "cc")
                .args(["-Wl,--incremental,--no-fork"])
                .args(link)
                .args(&inputs)
                .arg("-o")
                .arg(t.path(image))
                .env("BALD_CACHE", if image == "out" { t.path("cache") } else { "0".into() })
                .env("BALD_INTERNAL_REPLACE_SPACING", "0")
                .output()
                .unwrap();
            (output.status.success(), look(&t.path(image), &output))
        });
        assert_eq!(relinked, fresh, "step {step}");
    }
}

fn told(command: &str, args: &[&str], image: &Path) -> String {
    let output = Command::new(command).args(args).arg(image).env("LC_ALL", "C").output().unwrap();
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// What the image prints, or that it fails.
fn printed(image: &Path) -> Option<String> {
    let output = Command::new(image).output().ok()?;
    output.status.success().then(|| String::from_utf8_lossy(&output.stdout).into_owned())
}

fn warnings(_: &Path, output: &Output) -> Vec<String> {
    let log = String::from_utf8_lossy(&output.stderr).into_owned();
    log.lines().filter(|line| line.contains("warning: ")).map(str::to_owned).collect()
}

#[test]
fn the_last_text_relocation_takes_its_tags() {
    let reads = "extern const int shared; const int *const k __attribute__((section(\".rodata.k\"))) = &shared;\
        int g(void) { return *k; }";
    let main = format!("{MAIN}\nconst int shared = 4;");
    let link = ["-pie", "-Wl,-z,notext"];
    compare(
        (&["-O1", "-fno-pie", "-mcmodel=large"], &link),
        &[("main.c", &main), ("f.c", "int f(int x) { return x; }"), ("g.c", reads)],
        &[("g.c", "int g(void) { return 9; }"), ("g.c", reads)],
        |image, _| told("readelf", &["-dW"], image).contains("TEXTREL"),
    );
    compare(
        (&["-O1", "-fPIE"], &link),
        &[
            ("main.c", MAIN),
            ("f.c", "int f(int x) { return x; }"),
            ("g.c", "__asm__(\".section .rodata\\n.quad g\\n.previous\"); int g(void) { return 9; }"),
        ],
        &[("g.c", "int g(void) { return 9; }")],
        |image, _| told("readelf", &["-dW"], image).contains("TEXTREL"),
    );
}

#[test]
fn a_symbol_of_an_empty_section_goes_with_its_definition() {
    let empty = "__asm__(\".section .hollow,\\\"aw\\\"\\n.globl hollow\\nhollow:\\n.previous\"); \
        extern int hollow[]; int *p = hollow; int g(void) { return p != 0; }";
    for mode in ["-no-pie", "-pie"] {
        let compile = if mode == "-pie" { "-fPIE" } else { "-fno-pie" };
        compare(
            (&["-O1", compile], &[mode]),
            &[("main.c", MAIN), ("f.c", "int f(int x) { return x; }"), ("g.c", "int g(void) { return 9; }")],
            &[("g.c", empty), ("g.c", "int g(void) { return 9; }")],
            |image, _| told("nm", &[], image).lines().filter(|line| line.ends_with(" hollow")).count(),
        );
    }
}

/// The first and the last object may bound a table in the compiler's own
/// sections too, where a section is not named after a symbol as
/// `-fdata-sections` names it.
#[test]
fn a_table_in_the_compilers_sections_keeps_its_places() {
    for name in [".data.cmds", ".rodata.cmds", ".data.rel.ro.cmds"] {
        let bound =
            |symbol: &str| format!("__attribute__((section(\"{name}\"), used)) const long {symbol}[1] = {{0}};");
        let entries = |values: &str| {
            format!(
                "__attribute__((section(\"{name}\"), used)) static const long entries[] = {{{values}}}; \
                 int f(int x) {{ return x; }}"
            )
        };
        let main = "#include <stdio.h>\nextern const long first[], last[]; int f(int);\n\
            int main(void) { long sum = 0; const long *volatile at = first; \
            for (const long *p = at; p < last; p++) sum += *p; printf(\"%ld %d\\n\", sum, f(1)); }";
        let none = "int f(int x) { return x; }";
        let (first, last, two, three) = (bound("first"), bound("last"), entries("1, 2"), entries("1, 2, 4"));
        compare(
            (&["-O1"], &[]),
            &[("main.c", main), ("a.c", &first), ("f.c", &two), ("z.c", &last)],
            &[("f.c", &three), ("f.c", none), ("f.c", &two), ("f.c", &entries("1, 8"))],
            |image, _| printed(image),
        );
    }
}

/// Assembly may run on from one section into the next, which an edit must
/// leave next to it.
#[test]
fn code_that_runs_on_stays_next_to_what_it_runs_into() {
    let split = |head: usize, tail: usize| {
        format!(
            "__asm__(\".section .text.g,\\\"ax\\\"\\n.globl g\\ng: mov $1, %eax\\n{}\\n\\
             .section .text.rest,\\\"ax\\\"\\n{}\\nret\\n.previous\");",
            "add $1, %eax;".repeat(head),
            "add $9, %eax;".repeat(tail),
        )
    };
    // `gettid` returns too.
    let gettid = |head, tail| {
        let last = "mov %eax, %r8d; mov $186, %eax; syscall\\n.section .text.back,\\\"ax\\\"\\nmov %r8d, %eax\\n\\\n";
        split(head, tail)
            .replace("             .section .text.rest", &format!("{last}             .section .text.rest"))
    };
    let edits = |code: &dyn Fn(usize, usize) -> String| (code(1, 1), code(40, 1), code(1, 40));
    for (link, (small, long_head, long_tail)) in
        [(&[][..], edits(&split)), (&["-Wl,--no-eh-frame-hdr"], edits(&split)), (&[], edits(&gettid))]
    {
        compare(
            (&["-O1"], link),
            &[("main.c", MAIN), ("g.c", &small), ("f.c", "int f(int x) { return x; }")],
            &[
                ("g.c", &long_head),
                ("g.c", &long_tail),
                ("f.c", "int f(int x) { while (x > 9) x -= x / 3; return x * x; }"),
                ("g.c", &small),
            ],
            |image, _| printed(image),
        );
    }
}

#[test]
fn an_ordinary_use_of_a_thread_local_is_reported() {
    let provider = "__thread int v = 7; int g(void) { return v; }";
    compare(
        (&["-O1"], &[]),
        &[("main.c", MAIN), ("f.c", "int f(int x) { return x; }"), ("g.c", provider)],
        &[("f.c", "extern int v; int f(int x) { return x + v; }"), ("f.c", "int f(int x) { return x + 1; }")],
        |_, output| String::from_utf8_lossy(&output.stderr).contains("mismatches non-TLS"),
    );
}

#[test]
fn the_first_use_of_a_symbol_with_a_warning_warns() {
    let warned = "__asm__(\".section .gnu.warning.risky\\n.asciz \\\"risky is risky\\\"\\n.previous\"); \
        int risky(void) { return 2; } int g(void) { return 1; }";
    let plain = "int f(int x) { return x; }";
    let files = [("main.c", MAIN), ("f.c", plain), ("g.c", warned)];
    let uses = "int risky(void); int f(int x) { return x + risky(); }";
    compare((&["-O1"], &[]), &files, &[("f.c", uses), ("f.c", plain)], warnings);
    compare((&["-O1"], &[]), &files, &[("f.c", uses), ("f.c", plain)], |image, _| printed(image));
    // One the edit adds, and a shared library's.
    let own = "__asm__(\".section .gnu.warning\\n.asciz \\\"f is old\\\"\\n.previous\"); int f(int x) { return x; }";
    let library = "char *tmpnam(char *); int f(int x) { return x && tmpnam(0) ? x : 0; }";
    compare((&["-O1"], &[]), &files, &[("f.c", own), ("f.c", plain)], warnings);
    compare((&["-O1"], &[]), &files, &[("f.c", library), ("f.c", plain)], warnings);
}

#[test]
fn a_weak_reference_loads_no_member_when_its_definition_goes() {
    let weak = "extern int option(void) __attribute__((weak)); int f(int x) { return option ? option() : x; }";
    let strong = "int option(void); int f(int x) { return x + option(); }";
    let defines = "int option(void) { return 40; } int g(void) { return 1; }";
    for user in [weak, strong] {
        for (compile, link) in [("-fPIE", "-pie"), ("-fno-pie", "-no-pie")] {
            compare(
                (&["-O1", compile], &[link]),
                &[("main.c", MAIN), ("f.c", user), ("g.c", defines), ("lazy.c", "int option(void) { return 5; }")],
                &[("g.c", "int g(void) { return 1; }"), ("g.c", defines)],
                |image, _| printed(image),
            );
        }
    }
}

/// The edited object uses a function of an archive member the link had not
/// loaded, and that member uses the symbol the warning is about.
#[test]
fn an_archive_member_an_edit_loads_can_be_the_first_use_that_warns() {
    let warned = "__asm__(\".section .gnu.warning.risky\\n.asciz \\\"risky is risky\\\"\\n.previous\"); \
        int risky(void) { return 2; } int g(void) { return 1; }";
    let plain = "int f(int x) { return x; }";
    let member = "int risky(void); int lazy(void) { return risky(); }";
    let files = [("main.c", MAIN), ("f.c", plain), ("g.c", warned), ("lazy.c", member)];
    let loads = "int lazy(void); int f(int x) { return x + lazy(); }";
    for link in [&[][..], &["-Wl,--gc-sections"]] {
        compare((&["-O1"], link), &files, &[("f.c", loads), ("f.c", plain)], warnings);
    }
}

/// `--defsym` gives a thread-local another name, which unchanged objects
/// read through. A patch that laid the template out again left that name
/// out of the symbol table and its readers at the old offset.
#[test]
fn another_name_for_a_thread_local_follows_it() {
    let main = "#include <stdio.h>\nextern __thread int alias; int f(int);\n\
        int main(void) { printf(\"%d %d\\n\", alias, f(3)); return 0; }";
    let alone = "__thread int own = 7; int f(int x) { return own + x; }";
    let after = "__thread long before = 9; long peek(void) { return before; } \
        __thread int own = 7; int f(int x) { return own + x; }";
    let link = ["-Wl,--defsym=alias=own"];
    let files = [("main.c", main), ("f.c", alone)];
    compare((&["-O1"], &link), &files, &[("f.c", after), ("f.c", alone)], |image, _| {
        (printed(image), told("nm", &[], image).contains(" alias\n"))
    });
}

/// GNU ld applies a version script only to an image with a dynamic section.
#[test]
fn a_static_images_symbols_stay_global_under_a_version_script() {
    let script = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(script.path(), "{ global: main; local: *; };").unwrap();
    let script = format!("-Wl,--version-script={}", script.path().display());
    let files = [("main.c", MAIN), ("f.c", "int f(int x) { return x; }"), ("g.c", "int g(void) { return 1; }")];
    let edits = [("f.c", "int more = 4; int f(int x) { return x + more; }")];
    for kind in ["-static", "-static-pie", "-pie"] {
        compare((&["-O1", "-fPIE"], &[kind, &script]), &files, &edits, |image, _| {
            let symbols = told("nm", &[], image);
            let kind = |line: &str| line.split_once(' ').map(|(_, rest)| rest.to_owned());
            let named = |line: &String| [" f", " g", " more"].iter().any(|name| line.ends_with(name));
            symbols.lines().filter_map(kind).filter(named).collect::<Vec<_>>()
        });
    }
}

/// The dynamic table names the `-init` and `-fini` functions only while they
/// exist: a patch left one an edit adds uncalled, and the tag of one it
/// drops in place, with the address that function had.
#[test]
fn the_dynamic_table_follows_an_initializer_an_edit_adds_or_drops() {
    let none = "int f(int x) { return x; }";
    let both = "#include <unistd.h>\nint f(int x) { return x; }\n\
        void begin(void) { write(1, \"begin\\n\", 6); } void end(void) { write(1, \"end\\n\", 4); }";
    let files =
        [("main.c", MAIN), ("f.c", none), ("g.c", "#include <unistd.h>\nint g(void) { return write(1, \"\", 0); }")];
    let link = ["-Wl,-init,begin,-fini,end"];
    let edits = [("f.c", both), ("f.c", none)];
    compare((&["-O1", "-fPIE"], &link), &files, &edits, |image, _| {
        let tags = told("readelf", &["-dW"], image);
        (printed(image), ["(INIT)", "(FINI)"].map(|tag| tags.contains(tag)))
    });
}

/// `--warn-backrefs` names the reference that extracts a member from an
/// archive before it: an edit can make that another object's.
#[test]
fn an_edit_can_leave_a_backward_reference_to_warn_of() {
    let uses = "int lazy(void); int g(void) { return lazy(); }";
    let plain = "int g(void) { return 1; }";
    let member = "int lazy(void) { return 0; }";
    let late = "int lazy(void); int f(int x) { return x + lazy(); }";
    let files = [("main.c", MAIN), ("g.c", uses), ("lazy.c", member), ("f.c", late)];
    let edits = [("g.c", plain), ("f.c", "int f(int x) { return x; }"), ("f.c", late)];
    compare((&["-O1"], &["-Wl,--warn-backrefs"]), &files, &edits, warnings);
}

/// A program that reads a function's first bytes must find the function's,
/// not the jump a patch leaves where the function was.
#[test]
fn a_program_that_reads_a_moved_functions_bytes_finds_them() {
    let main = "#include <stdio.h>\nint f(int);\n\
        int main(void) { printf(\"%x %d\\n\", READ, f(1)); return 0; }";
    let small = "int f(int x) { return x * 5; }";
    let large = "int f(int x) { volatile int y = x; y *= 3; y ^= 5; y *= 7; y ^= 9; y *= 11; y ^= 13; return y; }";
    let larger = "int f(int x) { volatile int y = x; y *= 3; y ^= 5; y *= 7; y ^= 9; y *= 11; y ^= 13; \
        y *= 3; y ^= 5; y *= 7; y ^= 9; y *= 11; y ^= 13; y *= 3; y ^= 5; y *= 7; y ^= 9; y *= 11; return y; }";
    let [plain, whole] = ["0", "*(volatile unsigned *)f"].map(|read| main.replace("READ", read));
    let compile = ["-O1", "-fno-pie", "-fno-pic", "-fcf-protection=none"];
    let edits = [("f.c", large), ("f.c", larger), ("f.c", small)];
    compare((&compile, &["-no-pie"]), &[("main.c", &whole), ("f.c", small)], &edits, |image, _| printed(image));
    // An edit adds the first such read.
    let edits = [("main.c", whole.as_str()), ("f.c", large), ("f.c", larger)];
    compare((&compile, &["-no-pie"]), &[("main.c", &plain), ("f.c", small)], &edits, |image, _| printed(image));
}

/// Two objects define a template's function and the link keeps the first's:
/// GNU ld has the second's debug information describe that one, which is
/// all there is to tell its lines when the first was compiled without.
#[test]
fn debug_information_of_a_dropped_copy_describes_the_kept_one() {
    let template =
        "template<int K> struct T { __attribute__((noinline)) static int f(int x) { return x * 31 + K; } };\n";
    let first = format!("{template} int f(int x) {{ return T<3>::f(x); }}");
    let second = format!("{template} int g() {{ return T<3>::f(4); }}");
    let grown = format!("{second} int more(int x) {{ for (int i = 0; i < x; i++) x ^= i * 3; return x; }}");
    let main = "#include <stdio.h>\nint f(int), g();\nint main() { printf(\"%d %d\\n\", f(3), g()); return 0; }";
    // It describes the copy also where an earlier patch has moved that, and
    // left a jump in its place.
    let longer = "x ^= x >> 3; x *= 77; x ^= x >> 5; x *= 99; return x * 31";
    let larger = |source: &str| source.replace("return x * 31", longer);
    let (first_larger, second_larger) = (larger(&first), larger(&second));
    let edits = [("g.cc", &*grown), ("f.cc", &*first_larger), ("g.cc", &*second_larger)];
    let files = [("main.cc", main), ("f.cc", &first), ("g.cc", &second)];
    compare((&["-O1", "-g"], &[]), &files, &edits, |image, _| {
        let symbols = told("nm", &[], image);
        let kept = symbols.lines().find_map(|line| line.strip_suffix(" W _ZN1TILi3EE1fEi")).expect("the kept copy");
        let starts = format!("DW_AT_low_pc      : {:#x}", u64::from_str_radix(kept, 16).unwrap());
        told("readelf", &["-wi"], image).matches(&starts).count()
    });
}

/// An edit adds another copy of a template's function ahead of the only one,
/// and of another size: GNU ld has no debug information of the dropped copy
/// describe that one.
#[test]
fn debug_information_of_a_dropped_copy_leaves_a_different_new_one_alone() {
    let template = "template<int K> struct T { __attribute__((noinline)) static int f(int x) { BODY } };\n";
    let second = format!("{} int g() {{ return T<3>::f(4); }}", template.replace("BODY", "return x * 31 + K;"));
    let longer = template.replace("BODY", "x ^= x >> 3; x *= 77; x ^= x >> 5; x *= 99; return x * 31 + K;");
    let first = format!("{longer} int f(int x) {{ return T<3>::f(x); }}");
    let main = "#include <stdio.h>\nint f(int), g();\nint main() { printf(\"%d %d\\n\", f(3), g()); return 0; }";
    let files = [("main.cc", main), ("f.cc", "int f(int x) { return x; }"), ("g.cc", &second)];
    compare((&["-O1", "-g"], &[]), &files, &[("f.cc", &first)], |image, _| {
        let symbols = told("nm", &[], image);
        let kept = symbols.lines().find_map(|line| line.strip_suffix(" W _ZN1TILi3EE1fEi")).expect("the kept copy");
        let starts = format!("DW_AT_low_pc      : {:#x}", u64::from_str_radix(kept, 16).unwrap());
        told("readelf", &["-wi"], image).matches(&starts).count()
    });
}

/// With `--no-undefined-version`, LLD's default, the link fails once
/// nothing defines a name the version script spells out.
#[test]
fn an_edit_that_drops_a_name_the_version_script_lists_fails() {
    let scripts = [
        ("{ global: f; listed; local: *; };", "int f(int x) { return x; }", "int listed(void) { return 1; }"),
        (
            "{ global: f; extern \"C++\" { \"listed(int)\"; }; local: *; };",
            "int f(int x) { return x; }",
            "int listed(void) __asm__(\"_Z6listedi\"); int listed(void) { return 1; }",
        ),
    ];
    for (text, f, listed) in scripts {
        let script = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(script.path(), text).unwrap();
        let script = format!("-Wl,--no-undefined-version,--version-script={}", script.path().display());
        let whole = format!("{f} {listed}");
        let edits = [("f.c", f), ("f.c", &whole)];
        compare((&["-O1", "-fPIC"], &["-shared", &script]), &[("f.c", &whole)], &edits, |_, output| {
            String::from_utf8_lossy(&output.stderr).contains("symbol not defined")
                || String::from_utf8_lossy(&output.stderr).contains("undefined version")
        });
    }
}

#[test]
fn a_protected_export_can_lose_its_visibility() {
    let protected = "__attribute__((visibility(\"protected\"))) unsigned shown(unsigned x) { return x * 5 + 12; }";
    let plain = "unsigned shown(unsigned x) { return (17*x + x*x)/(x|1) + x%5; }";
    compare(
        (&["-O1", "-fPIC"], &["-shared"]),
        &[("f.c", protected)],
        &[("f.c", plain), ("f.c", protected)],
        |image, output| {
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let symbols = told("readelf", &["--dyn-syms", "--wide"], image);
            let row = symbols.lines().find(|line| line.ends_with(" shown")).unwrap();
            row.contains("PROTECTED")
        },
    );
}

/// A listed definition can be absent from the image. Detect its loss
/// from the original object's cache and from an earlier patch's records.
#[test]
fn a_collected_definition_still_satisfies_the_version_script() {
    for after_patch in [false, true] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let linker = bald_test_support_base::bald_as(t.dir.path(), "ld.lld");
        t.write("script", "{ global: f; listed; local: *; };");
        let flags = ["-O1", "-ffunction-sections", "-fno-stack-protector"];
        let main = t.obj("main.c", "unsigned f(unsigned); int main(void) { return f(3); }", &flags);
        let large = "unsigned f(unsigned x) { return (17*x + x*x)/(x|1) + x%5; }";
        let small = "unsigned f(unsigned x) { return 12+5*x; }";
        let listed = "int listed(void) { return 42; }";
        let edited = t.obj("f.c", &format!("{large} {listed}"), &flags);
        let link = |t: &TestDir| {
            Command::new(&linker)
                .current_dir(t.dir.path())
                .args(["--incremental", "--stats", "--no-fork", "--gc-sections", "-static", "-e", "main"])
                .args(["--no-undefined-version", "--version-script=script", "-o", "out"])
                .args([&main, &edited])
                .env("BALD_CACHE", t.path("cache"))
                .env("BALD_INTERNAL_REPLACE_SPACING", "0")
                .output()
                .unwrap()
        };
        let first = link(&t);
        assert!(first.status.success(), "{}", String::from_utf8_lossy(&first.stderr));
        assert!(!told("nm", &[], &t.path("out")).contains(" listed"));
        if after_patch {
            t.obj("f.c", &format!("{small} {listed}"), &flags);
            let patched = link(&t);
            let log = String::from_utf8_lossy(&patched.stderr);
            assert!(patched.status.success() && log.contains("replace-link:"), "{log}");
        }
        t.obj("f.c", if after_patch { large } else { small }, &flags);
        let failed = link(&t);
        let log = String::from_utf8_lossy(&failed.stderr);
        assert!(!failed.status.success() && log.contains("listed goes, which the version script lists"), "{log}");
        assert!(log.contains("symbol not defined"), "{log}");
    }
}

/// `-z cet-report` names each input that lacks a feature, once.
#[test]
fn an_object_that_loses_its_features_is_reported_once() {
    let marked = |source: &str| {
        format!(
            "__asm__(\".section .note.gnu.property,\\\"a\\\",@note\\n.p2align 3\\n.long 4, 16, 5\\n.asciz \\\"GNU\\\"\\n\\
             .long 0xc0000002, 4, 3, 0\\n.previous\");\n{source}"
        )
    };
    let (main, f) = (marked(MAIN), "int f(int x) { return x; }");
    let (g, marked_f) = (marked("int g(void) { return 1; }"), marked(f));
    let files = [("main.c", main.as_str()), ("f.c", &marked_f), ("g.c", &g)];
    let edits = [("f.c", f), ("f.c", &marked_f), ("f.c", f)];
    for report in ["cet-report=warning", "cet-report=warning,-z,ibt,-z,shstk"] {
        compare(
            (&["-O1", "-fcf-protection=none"], &[&format!("-Wl,-z,{report}")]),
            &files,
            &edits,
            |_, output: &Output| {
                let log = String::from_utf8_lossy(&output.stderr).into_owned();
                log.lines().filter(|line| line.contains("cet-report")).map(str::to_owned).collect::<Vec<_>>()
            },
        );
    }
}

/// An archive's member is no longer selected once the edit asks for none of
/// its names, also where the archive is in a thin one.
#[test]
fn a_nested_archives_member_nothing_asks_for_any_more_goes() {
    let main = "#include <stdio.h>\n__attribute__((weak)) int o(void); int g(void);\n\
        int main(void) { printf(\"%d %d\\n\", o ? o() : -1, g()); return 0; }";
    let (asks, alone) = ("int o2(void); int g(void) { return o2(); }", "int g(void) { return 9; }");
    let member = "int o(void) { return 4; } int o2(void) { return 5; }";
    for name in ["lazy.c", "lazy_nested.c"] {
        let files = [("main.c", main), ("g.c", asks), (name, member)];
        compare((&["-O1"], &[]), &files, &[("g.c", alone), ("g.c", asks), ("g.c", alone)], |image, _| printed(image));
    }
}

/// Nor is a member kept for a name a shared library ahead of its archive
/// has: the program's reference binds to the library's.
#[test]
fn a_member_a_library_ahead_stands_in_for_goes() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.obj("shared.c", "int o(void) { return 40; }", &["-fPIC"]);
    let library = t.path("libshared.so");
    output_ok(Command::new("cc").arg("-shared").arg(object).arg("-o").arg(&library), "link the library");
    let (library, directory) = (library.display().to_string(), t.path("").display().to_string());
    let main = "#include <stdio.h>\nint o(void); int g(void);\n\
        int main(void) { printf(\"%d %d\\n\", o(), g()); return 0; }";
    let (asks, alone) = ("int o2(void); int g(void) { return o2(); }", "int g(void) { return 9; }");
    let files = [("main.c", main), ("g.c", asks), ("lazy.c", "int o(void) { return 4; } int o2(void) { return 5; }")];
    let rpath = format!("-Wl,--no-as-needed,-rpath,{directory}");
    for named in [vec![library], vec![format!("-L{directory}"), "-lshared".to_owned()]] {
        let link: Vec<&str> = std::iter::once(&rpath).chain(&named).map(String::as_str).collect();
        compare((&["-O1"], &link), &files, &[("g.c", alone), ("g.c", asks), ("g.c", alone)], |image, _| printed(image));
    }
}

/// A weak definition that shares no byte with anything else: at an empty
/// section, in a group or not, and in strings merged with other objects'.
/// Once it is gone, an unchanged object's weak reference to it is null.
#[test]
fn a_deleted_weak_definition_without_bytes_of_its_own_is_gone() {
    let main = "#include <stdio.h>\nextern char mark[] __attribute__((weak));\nchar *volatile seen = mark;\n\
                int f(int);\nint main(void) { printf(\"%d %d\\n\", seen != 0, f(1)); return 0; }";
    let code = "int f(int x) { return x + 3; }\n";
    for section in [
        ".rodata.mark,\\\"a\\\"\\n.weak mark\\nmark:",
        ".rodata.mark,\\\"aG\\\",@progbits,mark,comdat\\n.weak mark\\nmark:",
        ".rodata.str1.1,\\\"aMS\\\",@progbits,1\\n.weak mark\\nmark: .string \\\"only here\\\"",
    ] {
        let marked = format!("{code}__asm__(\".pushsection {section}\\n.popsection\");\n");
        compare(
            (&["-O1", "-ffunction-sections"], &[]),
            &[("main.c", main), ("f.c", &marked)],
            &[("f.c", code)],
            |image, _| printed(image).expect("the program runs"),
        );
    }
}

/// An object's common variable keeps no archive member out: a reference that
/// comes ahead of the archive loads the one that gives it a value.
#[test]
fn a_new_reference_to_a_common_variable_loads_its_member() {
    let Some(t) = TestDir::x86_64() else { return };
    let lld = bald_test_support_base::bald_as(t.dir.path(), "ld.lld");
    let lld = [format!("-B{}", lld.parent().unwrap().display()), "-fuse-ld=lld".to_owned()];
    let lld: Vec<&str> = lld.iter().map(String::as_str).collect();
    let (asks, alone) = ("extern int x; int f(int n) { return x + n; }", "int f(int n) { return n; }");
    let files =
        [("main.c", MAIN), ("f.c", alone), ("lazy.c", "int x = 77;"), ("g.c", "int x; int g(void) { return x; }")];
    let edits = [("f.c", asks), ("f.c", alone), ("f.c", asks)];
    for link in [&[][..], &lld] {
        compare((&["-O1", "-fcommon"], link), &files, &edits, |image, _| printed(image));
    }
}

/// An object that still has its copy of such a string is patched: rustc has most objects of a program define
/// `__rustc_debug_gdb_scripts_section__` so, and each edit of one linked in full.
#[test]
fn an_edit_that_keeps_a_weak_string_merged_with_others_is_patched() {
    let main = "#include <stdio.h>\nextern char mark[] __attribute__((weak));\nchar *volatile seen = mark;\n\
                int f(int);\nint main(void) { printf(\"%s %d\\n\", seen, f(1)); return 0; }";
    let object = |code: &str, text: &str| {
        format!(
            "{code}__asm__(\".pushsection .marks,\\\"aMS\\\",@progbits,1\\n.weak mark\\n.type mark, @object\\n\
             .size mark, 5\\nmark: .string \\\"{text}\\\"\\n.popsection\");\n"
        )
    };
    let first = "int f(int x) { return x + 3; }\n";
    // (New code: other edits are patched in place.)
    let edited = "int puts(const char *); int h(int x) { puts(\"more\"); return x * 7; }\n\
                  int f(int x) { return h(x) + h(x + 1); }\n";
    for (text, patches) in [("here", true), ("away", false)] {
        let links = std::cell::Cell::new(0);
        compare(
            (&["-O1", "-ffunction-sections"], &["-Wl,--stats"]),
            &[("main.c", main), ("f.c", &object(first, "here")), ("g.c", &object("", "here"))],
            &[("f.c", &object(edited, text))],
            |image, output| {
                // The third link is the relink of the edit.
                let relink = links.replace(links.get() + 1) == 2;
                let patched = String::from_utf8_lossy(&output.stderr).contains("incremental re-place: ");
                (printed(image).expect("the program runs"), !relink || patched == patches)
            },
        );
    }
}

/// Such a string goes with the last object that has it, also if a patch laid that object out before, whole or for a
/// section that nothing used: the image kept the string, and a weak reference still found it.
#[test]
fn a_weak_string_goes_from_an_object_that_a_patch_laid_out() {
    let main = "#include <stdio.h>\nextern char mark[] __attribute__((weak));\nchar *volatile seen = mark;\n\
                int f(int); int g(int);\n\
                int main(void) { printf(\"%s %d %d\\n\", seen ? seen : \"none\", f(1), g(2)); return 0; }";
    let mark = "__asm__(\".pushsection .rodata.str1.1,\\\"aMS\\\",@progbits,1\\n.weak mark\\n.type mark, @object\\n\
                .size mark, 5\\nmark: .string \\\"here\\\"\\n.popsection\");\n";
    let first = "int unused(int x) { return x - 9; }\nint f(int x) { return x + 3; }\n";
    let edited = "int puts(const char *); int unused(int x) { return x - 9; }\n\
                  int h(int x) { puts(\"more\"); return x * 7; }\nint f(int x) { return h(x) + h(x + 1); }\n";
    let (marked, edited_marked) = (format!("{mark}{first}"), format!("{mark}{edited}"));
    let g = "int g(int x) { return x; }";
    let uses_more = "int unused(int); extern int more; int g(int x) { return unused(x) + more; }\nint more = 2;";
    for (earlier, link) in [(("f.c", edited_marked.as_str()), None), (("g.c", uses_more), Some("-Wl,--gc-sections"))] {
        let links = std::cell::Cell::new(0);
        let mut options = vec!["-Wl,--stats"];
        options.extend(link);
        compare(
            (&["-O1", "-ffunction-sections"], &options),
            &[("main.c", main), ("f.c", &marked), ("g.c", g)],
            &[earlier, ("f.c", edited)],
            |image, output| {
                // The third link is the relink of the earlier edit.
                let relink = links.replace(links.get() + 1) == 2;
                let patched = String::from_utf8_lossy(&output.stderr).contains("incremental re-place: ");
                (printed(image).expect("the program runs"), !relink || patched)
            },
        );
    }
}

/// GNU ld binds a weak name nothing defines by all the references to it: zero, if code of a position-dependent executable
/// takes the address; the loader's, in a PIE's data too, if any object loads it through the GOT. An edit in another
/// object left what it does not lay out as it was.
#[test]
fn an_edit_that_changes_how_a_weak_name_nothing_defines_is_bound_is_not_patched() {
    let nothing = |name: &str| format!("void *{name}(void) {{ return 0; }}");
    let direct = |name: &str| {
        format!(
            "__asm__(\".weak hook\"); void *{name}(void) {{ void *p; __asm__(\"movl $hook, %k0\" : \"=r\"(p)); return p; }}"
        )
    };
    let loads = |name: &str| {
        format!(
            "__asm__(\".weak hook\");\
             void *{name}(void) {{ void *p; __asm__(\"movq hook@GOTPCREL(%%rip), %0\" : \"=r\"(p)); return p; }}"
        )
    };
    let word = |name: &str| {
        format!(
            "extern int hook(void) __attribute__((weak)); void *volatile word_{name} = (void *)hook;\
             void *{name}(void) {{ return word_{name}; }}"
        )
    };
    let main = "void *f(void); void *g(void); int main(void) { return f() != 0 || g() != 0; }";
    for (pie, unchanged, first, edited) in [
        (false, direct("g"), nothing("f"), loads("f")),
        (false, direct("g"), direct("f"), loads("f")),
        (false, loads("g"), direct("f"), nothing("f")),
        (true, word("g"), nothing("f"), loads("f")),
        (true, word("g"), loads("f"), nothing("f")),
        (true, word("g"), loads("f"), word("f")),
        (true, nothing("g"), loads("f"), word("f")),
    ] {
        let (compile, link) = if pie { ("-fPIE", "-pie") } else { ("-fno-pie", "-no-pie") };
        compare(
            (&["-O1", compile], &[link]),
            &[("main.c", main), ("g.c", &unchanged), ("f.c", &first)],
            &[("f.c", &edited)],
            |image, _| {
                let relocations = told("readelf", &["-rW"], image);
                relocations.lines().filter(|line| line.contains(" hook")).count()
            },
        );
    }
}
