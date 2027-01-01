use super::*;
use bald_test_support_drivers::CheckedCommand;

/// A clang driver that links with Bald as `ld.lld`.
fn clang_link(t: &TestDir) -> Command {
    let mut command = Command::new("clang");
    command.arg(format!("--ld-path={}", lld(t).display())).current_dir(t.dir.path());
    command
}

/// LLD #248619: a local-dynamic TLS access (TLSLD + DTPOFF32) to a variable
/// defined only in a shared library linked `-pie` without a diagnostic and
/// read thread-pointer offset 0; GNU ld rejects it.
#[test]
fn lld_248619_local_dynamic_access_to_shared_library_tls_is_an_error() {
    let Some(t) = host_has(&["clang"]).then(TestDir::new) else { return };
    write(&t, "provider.c", "_Thread_local int tvar = 37;\n");
    write(&t, "consumer.c", "extern _Thread_local int tvar;\nint main(void) { return tvar == 37 ? 0 : 1; }\n");
    tool(&t, "clang", &["-O0", "-fPIC", "-c", "provider.c", "-o", "provider.o"]);
    tool(&t, "clang", &["-O0", "-fPIC", "-ftls-model=local-dynamic", "-c", "consumer.c", "-o", "consumer.o"]);
    link_ok(&t, &["-shared", "-soname", "libt.so", "provider.o", "-o", "libt.so"]);
    let out = clang_link(&t).args(["-pie", "consumer.o", "./libt.so", "-o", "lld.out"]).output().unwrap();
    assert!(!out.status.success(), "the local-dynamic access to a shared-library variable linked");
    let text = stderr(&out);
    assert!(text.contains("tvar") && !text.contains("panicked"), "{text}");
    // The objects already are -fPIC: the advice must name the explicit model.
    assert!(text.contains("-ftls-model=local-dynamic") && !text.contains("recompile with -fPIC"), "{text}");
}

/// LLD #225546: with `--wrap=memcpy`, an LTO object whose memcpy is lowered
/// to an intrinsic, and `__wrap_memcpy` defined in another LTO object,
/// ld.lld reported `__wrap_memcpy` undefined: LTO dropped the wrapper before
/// the call to memcpy was materialized. GNU ld links and wraps it.
#[test]
fn lld_225546_wrap_of_memcpy_lowered_by_lto_resolves_the_wrapper() {
    let Some(t) = host_has(&["clang"]).then(TestDir::new) else { return };
    write(
        &t,
        "fail.c",
        "#include <string.h>\nchar dst[64];\n\
         int main(int argc, char **argv) { memcpy(dst, argv[0], (unsigned)argc); return dst[0] == 42 ? 0 : 1; }\n",
    );
    write(
        &t,
        "wrap.c",
        "#include <stddef.h>\nvoid *__real_memcpy(void *, const void *, size_t);\n\
         void *__wrap_memcpy(void *d, const void *s, size_t n) {\n  __real_memcpy(d, s, n);\n  \
         ((char *)d)[0] = 42;\n  return d;\n}\n",
    );
    tool(&t, "clang", &["-O2", "-flto", "-c", "fail.c", "-o", "fail.o"]);
    tool(&t, "clang", &["-O2", "-flto", "-c", "wrap.c", "-o", "wrap.o"]);
    clang_link(&t).args(["-flto", "fail.o", "wrap.o", "-Wl,--wrap=memcpy", "-o", "w.out"]).checked_output();
    let status = Command::new(t.path("w.out")).status().unwrap();
    assert_eq!(status.code(), Some(0), "memcpy was not wrapped");
}

/// LLD #148805: ThinLTO objects built with different `-fprofile-use` data
/// failed with "Function Import: link error: linking module flags
/// 'ProfileSummary': IDs have conflicting values", which reads like an
/// internal error. The diagnostic should say the modules were compiled
/// with different profile data.
#[test]
fn lld_148805_conflicting_profile_summaries_name_the_profile_mismatch() {
    let Some(t) = host_has(&["clang", "llvm-profdata"]).then(TestDir::new) else { return };
    write(&t, "a.c", "extern int bar(int argc);\nint main(int argc, char **argv) { return bar(argc); }\n");
    write(
        &t,
        "b.c",
        "int bar(int n) {\n  if (n == 1)\n    return 0;\n  else if (n % 2 == 1)\n    return bar(3 * n + 1);\n  \
         return bar(n / 2);\n}\n",
    );
    tool(&t, "clang", &["-O2", "-fprofile-generate", "a.c", "b.c", "-o", "gen"]);
    for (profile, args) in [("a", &[][..]), ("b", &["foo"][..])] {
        Command::new(t.path("gen"))
            .args(args)
            .env("LLVM_PROFILE_FILE", t.path(&format!("{profile}.profraw")))
            .checked_as("instrumented run");
        tool(&t, "llvm-profdata", &["merge", &format!("-output={profile}.profdata"), &format!("{profile}.profraw")]);
        tool(
            &t,
            "clang",
            &["-O2", "-flto=thin", &format!("-fprofile-use={profile}.profdata"), "-c", &format!("{profile}.c")],
        );
    }
    let out = clang_link(&t).args(["-O2", "-flto=thin", "a.o", "b.o", "-o", "p.out"]).output().unwrap();
    if out.status.success() {
        return; // Linking them is at least as good as a clear diagnostic.
    }
    let text = stderr(&out);
    assert!(text.contains("a.o") && text.contains("b.o"), "{text}");
    assert!(text.to_lowercase().contains("profile data"), "the diagnostic does not say the profiles differ:\n{text}");
}

/// Only the errors within `--error-limit` are written out, in the order of
/// their first references; the rest are counted.
#[test]
fn undefined_symbols_past_the_error_limit_are_only_counted() {
    let Some(t) = host_has(&["clang"]).then(TestDir::new) else { return };
    write(
        &t,
        "u.s",
        ".globl _start\n_start:\n.section .text.one,\"ax\"\ncall _Z3foov\ncall zz\ncall hid\n\
         .section .text.two,\"ax\"\ncall _Z3barv\ncall _Z3foov\n.hidden hid\n",
    );
    tool(&t, "clang", &["--target=x86_64-linux-gnu", "-c", "u.s", "-o", "u.o"]);
    let expected =
        ["undefined symbol: foo()", "undefined symbol: zz", "undefined hidden symbol: hid", "undefined symbol: bar()"];
    for limit in 0..=4 {
        let out = link(&t, &[&format!("--error-limit={limit}"), "u.o", "-o", "undefined.out"]);
        assert_diagnosed(&out, &[]);
        let text = stderr(&out);
        let listed: Vec<_> = text.lines().filter_map(|line| Some(&line[line.find("undefined ")?..])).collect();
        assert_eq!(listed, expected[..if limit == 0 { 4 } else { limit }], "{text}");
        let more = (1..4).contains(&limit).then(|| format!("to see all {} more)", 4 - limit));
        assert_eq!(more.is_some(), text.contains("too many errors"), "{text}");
        assert!(more.is_none_or(|more| text.contains(&more)), "{text}");
    }
}

/// One site has four errors and an unresolved weak symbol. Sort that
/// group before applying the limit, then continue with the next site.
#[test]
fn tied_undefined_symbols_are_sorted_before_limiting_source_reports() {
    let Some(t) = host_has(&["clang"]).then(TestDir::new) else { return };
    write(
        &t,
        "report.c",
        r#"__attribute__((naked))
void _start(void) {
  __asm__ (".globl zulu, alpha, beta, hide, foo\n.weak soft\n.hidden hide\n"
      ".reloc ., R_X86_64_64, zulu\n.reloc ., R_X86_64_64, hide\n"
      ".reloc ., R_X86_64_64, beta\n.reloc ., R_X86_64_64, alpha\n"
      ".reloc ., R_X86_64_64, soft\n.quad 0\n.quad foo\n");
}
"#,
    );
    tool(&t, "clang", &["--target=x86_64-linux-gnu", "-g", "-c", "report.c", "-o", "u.o"]);
    let expected = ["hide", "alpha", "beta", "zulu", "foo"];
    for limit in 0..=5 {
        let out = link(&t, &[&format!("--error-limit={limit}"), "u.o", "-o", "undefined.out"]);
        assert_diagnosed(&out, &[]);
        let text = stderr(&out);
        let listed: Vec<_> =
            text.lines().filter_map(|line| line.split_once("symbol: ").map(|(_, name)| name)).collect();
        let shown = if limit == 0 { 5 } else { limit };
        assert_eq!(listed, expected[..shown], "{text}");
        assert_eq!(text.matches(">>> referenced by report.c:").count(), shown, "{text}");
        assert_eq!(text.contains("too many errors"), shown < 5, "{text}");
        if shown < 5 {
            assert!(text.contains(&format!("to see all {} more)", 5 - shown)), "{text}");
        }
    }
}
