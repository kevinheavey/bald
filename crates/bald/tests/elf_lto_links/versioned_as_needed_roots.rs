#![cfg(target_os = "linux")]
use crate::support::GnuCase as Case;

/// GNU ld lets the IR reference to `f` bind the later needed library's plain
/// `f` here: the `-u` root does not make the earlier `--as-needed` library's
/// `f@@L1_1` needed once a needed library supplies `f`. In `gcc -flto -Wl,-u,f
/// m.o -L. -Wl,--as-needed -lL1 -Wl,--no-as-needed -lL0` (IR `m.o` calls `f`;
/// `libL1.so` defines `f@@L1_1`; `libL0.so` defines `f`), GNU ld 2.44 writes
/// only `NEEDED libL0.so` and the program prints `L0`. Without `-u`, without
/// `-flto`, or with `--as-needed` still in effect for `-lL0` both linkers
/// agree.
#[test]
fn gnu_undefined_root_beside_ir_reference_binds_a_later_needed_library() {
    let Some(case) = Case::with_lto(&["gcc", "readelf"], &[]) else { return };
    case.write("L1.map", "L1_1 { global: *; };\n");
    case.compile(&["-fPIC"], "l1.c", "const char *f(void) { return \"L1\"; }\n");
    case.compile(&["-fPIC"], "l0.c", "const char *f(void) { return \"L0\"; }\n");
    case.shared_with(&["l1.o", "-Wl,--version-script=L1.map", "-Wl,-soname,libL1.so", "-o", "libL1.so"]);
    case.shared_with(&["l0.o", "-Wl,-soname,libL0.so", "-o", "libL0.so"]);
    case.compile(
        &["-flto"],
        "m.c",
        "#include <stdio.h>\nconst char *f(void);\nint main(void) { puts(f()); return 0; }\n",
    );
    let args = ["-flto", "-Wl,-u,f", "m.o", "-L.", "-Wl,--as-needed", "-lL1", "-Wl,--no-as-needed", "-lL0"];
    let expected = ("L0\n".to_owned(), vec!["libL0.so".to_owned()]);
    if case.reference() {
        case.link("ref", "ref.out", &args);
        assert_eq!((case.run("ref.out"), case.needed("ref.out")), expected, "GNU ld 2.44");
    }
    case.link("bald", "bald.out", &args);
    assert_eq!(
        (case.run("bald.out"), case.needed("bald.out")),
        expected,
        "the needed libL0.so supplies f; the -u root does not retain libL1.so"
    );
}

/// When an IR object's reference to another name already makes the
/// `--as-needed` library needed in GNU ld's first pass, that library's
/// definition settles the command-line root too, so the later archive member is
/// not extracted. In `gcc -flto -Wl,-u,f m.o -L. -lL -lA` (IR `m.o` calls `f`
/// and `g`; `libL.so` defines both; `libA.a(a.o)` defines `f` beside a
/// constructor), GNU ld 2.44 leaves `a.o` out and the program prints `L Lg`.
/// Without the reference to `g` both linkers extract `a.o`; without `-u`,
/// without `-flto` or with `--no-as-needed` both agree on `L`.
#[test]
fn gnu_undefined_root_is_settled_by_a_library_needed_for_other_ir_demand() {
    let Some(case) = Case::with_lto(&["gcc", "ar", "readelf"], &[]) else { return };
    case.compile(&["-fPIC"], "l.c", "const char *f(void) { return \"L\"; }\nconst char *g(void) { return \"Lg\"; }\n");
    case.shared_with(&["l.o", "-Wl,-soname,libL.so", "-o", "libL.so"]);
    case.compile(
        &[],
        "a.c",
        "#include <stdio.h>\nconst char *f(void) { return \"A\"; }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor A\"); }\n",
    );
    case.ar("libA.a", &["a.o"]);
    case.compile(
        &["-flto"],
        "m.c",
        "#include <stdio.h>\nconst char *f(void);\nconst char *g(void);\n\
         int main(void) { puts(f()); puts(g()); return 0; }\n",
    );
    let args = ["-flto", "-Wl,-u,f", "m.o", "-L.", "-Wl,--as-needed", "-lL", "-lA", "-Wl,--no-as-needed"];
    if case.reference() {
        case.link("ref", "ref.out", &args);
        assert_eq!(case.run("ref.out"), "L\nLg\n", "GNU ld 2.44");
    }
    case.link("bald", "bald.out", &args);
    assert_eq!(case.run("bald.out"), "L\nLg\n", "libL.so, needed for g, settles the -u root before libA.a");
}

/// Without LTO GNU ld refuses this link (the reference is read after both
/// providers). With a claimed IR file it rescans the inputs from the first
/// claimed file once the plugin has added its objects, in command-line order,
/// so the shared library, reopened first, supplies the name. In `gcc -flto m.o
/// -L. -lL -lA n.o` (IR `m.o` calls `n`; native `n.o` defines `n` calling `f`;
/// `libL.so` defines `f`; `libA.a(a.o)` defines `f` beside a constructor), GNU
/// ld 2.44 writes `NEEDED libL.so`, leaves `a.o` out and the program prints
/// `L`. With an IR `n.o` or with `--no-as-needed` both linkers print `L`.
#[test]
fn gnu_post_plugin_rescan_reopens_an_as_needed_library_before_a_later_archive() {
    let Some(case) = Case::with_lto(&["gcc", "ar", "readelf"], &[]) else { return };
    case.compile(&["-fPIC"], "l.c", "const char *f(void) { return \"L\"; }\n");
    case.shared_with(&["l.o", "-Wl,-soname,libL.so", "-o", "libL.so"]);
    case.compile(
        &[],
        "a.c",
        "#include <stdio.h>\nconst char *f(void) { return \"A\"; }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor A\"); }\n",
    );
    case.ar("libA.a", &["a.o"]);
    case.compile(&[], "n.c", "#include <stdio.h>\nconst char *f(void);\nvoid n(void) { puts(f()); }\n");
    case.compile(&["-flto"], "m.c", "void n(void);\nint main(void) { n(); return 0; }\n");
    let args = ["-flto", "m.o", "-L.", "-Wl,--as-needed", "-lL", "-lA", "n.o", "-Wl,--no-as-needed"];
    let expected = ("L\n".to_owned(), vec!["libL.so".to_owned()]);
    if case.reference() {
        case.link("ref", "ref.out", &args);
        assert_eq!((case.run("ref.out"), case.needed("ref.out")), expected, "GNU ld 2.44");
    }
    case.link("bald", "bald.out", &args);
    assert_eq!(
        (case.run("bald.out"), case.needed("bald.out")),
        expected,
        "the post-plugin rescan reopens libL.so before libA.a"
    );
}
