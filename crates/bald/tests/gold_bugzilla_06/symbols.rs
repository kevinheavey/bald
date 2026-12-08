//! Symbol resolution: undefined IFUNCs, shared-library undefineds and
//! hidden definitions.

use super::*;

/// Gold PR 14754: a call to an undefined symbol typed
/// `%gnu_indirect_function` hit "internal error in dynsym_index" instead of
/// the usual diagnostic. The link must fail cleanly with an undefined
/// reference to `foo`.
#[test]
fn pr_14754_undefined_ifunc_is_an_undefined_reference() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("t", ".type foo,%gnu_indirect_function\n.globl _start\n_start:\n\tcall foo\n");
    for mode in [&["-static"][..], &["-pie"][..]] {
        let out = f.gold(&[mode, &["t.o", "-o", "t"]].concat());
        let text = rejected(&out, "undefined IFUNC");
        assert!(text.contains("undefined") && text.contains("foo"), "{mode:?}: {text}");
        assert!(!text.contains("internal error"), "{mode:?}: {text}");
    }
}

/// Gold PR 15153: with --no-allow-shlib-undefined, a shared library's strong
/// reference to `xxx` went unreported because the executable only had a weak
/// undefined `xxx`; the program then died with "symbol lookup error". GNU ld
/// reports the undefined `xxx`, and so must the link.
#[test]
#[ignore = "Bald follows LLD here (gold PR 15153): in its gold personality a weak undefined in the executable hides the library's strong undefined"]
fn pr_15153_no_allow_shlib_undefined_sees_through_weak_undefined() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "foo.c",
        "extern int xxx __attribute__((weak));\nextern int bar ();\nint main () { bar (); return xxx; }\n",
        &[],
    );
    f.cc("gcc", "yyy.c", "extern int xxx;\nint bar (void) { return xxx; }\n", &["-fPIC"]);
    f.run_ok("gcc", &["-shared", "yyy.o", "-o", "libyyy.so"]);
    let out =
        f.driver_link("gcc", &["-Wl,--no-allow-shlib-undefined", "foo.o", "libyyy.so", "-Wl,-rpath,.", "-o", "y"]);
    assert!(!out.status.success(), "link succeeded; ./y fails with: {}", stderr(&f.exec("y")));
    assert!(stderr(&out).contains("xxx"), "{}", stderr(&out));
}

/// Gold PR 15574: gold warned "hidden symbol 'foo' ... is referenced by DSO"
/// although another library supplies a default-visibility `foo`. The link
/// must be quiet, keep the hidden `foo` out of the dynamic symbol table and
/// bind the library's reference to the library definition.
#[test]
fn pr_15574_hidden_definition_with_dso_definition_links_quietly() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "v.c", "#include <stdio.h>\nvoid foo(void) { puts(\"dso foo\"); }\n", &["-fPIC"]);
    f.cc(
        "gcc",
        "u.c",
        "#include <stdio.h>\nvoid foo(void);\nvoid bar(void) { puts(\"dso bar\"); foo(); }\n",
        &["-fPIC"],
    );
    f.run_ok("gcc", &["-shared", "v.o", "-o", "libv.so"]);
    f.run_ok("gcc", &["-shared", "u.o", "-o", "libu.so"]);
    f.write(
        "t.c",
        "#define _GNU_SOURCE\n#include <stdio.h>\n#include <dlfcn.h>\n\
         void foo(void) __attribute__((visibility(\"hidden\")));\n\
         void foo(void) {\n  puts(\"exe foo\");\n  ((void (*)(void))dlsym(RTLD_DEFAULT, \"foo\"))();\n}\n\
         void bar(void);\nint main() { foo(); bar(); return 0; }\n",
    );
    let out =
        f.driver_link_ok("gcc", &["t.c", "-Wl,--no-as-needed", "-L.", "-lu", "-lv", "-ldl", "-Wl,-rpath,.", "-o", "t"]);
    assert!(!stderr(&out).contains("hidden"), "unexpected warning:\n{}", stderr(&out));
    let dynsym = f.readelf(&["--dyn-syms"], "t");
    assert!(
        !dynsym.lines().any(|line| line.split_whitespace().nth(7) == Some("foo") && !line.contains("UND")),
        "{dynsym}"
    );
    let run = f.exec("t");
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(stdout(&run), "exe foo\ndso foo\ndso bar\ndso foo\n");
}
