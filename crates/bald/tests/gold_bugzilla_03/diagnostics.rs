//! Errors the linker must report instead of crashing or linking silently.

use super::*;

const TLS_USER: &str = "extern __thread int i;\n\nint f(void)\n{\n    return i;\n}\n";

/// Gold PR 11317: an undefined `__thread` variable in a program with no TLS
/// segment hit an assertion in relocate_tls. It must be a clean "undefined
/// symbol" error, on x86-64 and i386.
#[test]
fn pr_11317_undefined_tls_symbol_is_a_clean_error() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("p.c", TLS_USER);
    f.run_ok("gcc", &["-O2", "-fno-pic", "-c", "p.c", "-o", "p64.o"]);
    let mut links = vec![vec!["p64.o", "-o", "p64"]];
    if f.have_m32() {
        f.run_ok("gcc", &["-m32", "-O2", "-fno-pic", "-c", "p.c", "-o", "p32.o"]);
        links.push(vec!["-m", "elf_i386", "p32.o", "-o", "p32"]);
    }
    for args in links {
        let out = f.gold(&args);
        let text = rejected(&out, "undefined TLS symbol");
        assert!(text.contains("undefined") && text.contains('i'), "{args:?}: {text}");
    }
}

/// Gold PR 12220 (second part): undefined-reference errors lost their
/// `file:line` when the object's line table was compressed into
/// `.zdebug_line`. The location must be reported as for uncompressed
/// debug info. GNU ld 2.44 reads `.zdebug_line`; ld.lld 23, whose rules
/// Bald follows under the gold name, gives no line for it.
#[test]
fn pr_12220_undefined_reference_reports_line_from_zdebug_line() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    // Keep the line table compressible even with a short build path.
    let padding = "  ++n;\n".repeat(256);
    f.write("a.c", &format!("extern int undef_fn1(void);\n\nint g(void)\n{{\n  return undef_fn1();\n}}\nint h(int n) {{\n{padding}  return n;\n}}\n"));
    for (object, flag) in [
        ("plain.o", None),
        ("zgnu.o", Some("-Wa,--compress-debug-sections=zlib-gnu")),
        ("zlib.o", Some("-Wa,--compress-debug-sections=zlib")),
    ] {
        let mut args = vec!["-g", "-O0", "-c", "a.c", "-o", object];
        args.extend(flag);
        f.run_ok("gcc", &args);
        let text = rejected(&f.bfd(&["-e", "g", object, "-o", "out"]), object);
        assert!(text.contains("undef_fn1") && text.contains("a.c:5"), "{object}: no a.c:5 in\n{text}");
        let stripped = rejected(&f.bfd(&["-S", "-e", "g", object, "-o", "out"]), object);
        assert!(stripped.contains("undef_fn1") && stripped.contains("a.c:5"), "{object}: {stripped}");
        let text = rejected(&f.gold(&["-e", "g", object, "-o", "out"]), object);
        assert_eq!(text.contains("a.c:5"), object != "zgnu.o", "{object}: {text}");
    }
}

/// Gold PR 12279: a TLS definition (`__thread int n`) used through a non-TLS
/// reference (`extern int n`) linked silently into a program that crashed.
/// GNU ld rejects the mismatch ("TLS definition ... mismatches non-TLS
/// reference"), as does gold since the fix. The `ld.gold` name links with
/// LLD's semantics, and LLD 23 compares only typed references: GCC writes
/// `extern int n` untyped, so it links, as configure probes for an
/// `extern int errno` expect.
#[test]
fn pr_12279_tls_definition_with_non_tls_reference_is_an_error() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc("1.c", "__thread int n;\n", &[]);
    f.gcc("2.c", "extern int n;\n\nint main(void)\n{\n  return n;\n}\n", &[]);
    for order in [["1.o", "2.o"], ["2.o", "1.o"]] {
        let out = f.bfd(&[order[0], order[1], "-o", "a.out"]);
        let text = rejected(&out, "TLS/non-TLS mismatch");
        assert!(text.contains('n') && text.contains("TLS"), "{order:?}: {text}");
        f.gold_ok(&[order[0], order[1], "-o", "a.out"]);
    }
}
