use super::*;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;

/// A library that calls its own exported IFUNC leaves it preemptible, as GNU
/// ld does: it calls through its PLT and exports the IFUNC, whose resolver
/// the loader runs for every module, so addresses agree across them.
#[test]
fn an_ifunc_a_library_calls_stays_preemptible() {
    check_preemptible_ifunc(&[]);
}

/// -Bsymbolic-functions binds STT_FUNC only, as in lld: an IFUNC keeps the
/// loader-mediated binding, so its address still agrees across modules.
#[test]
fn bsymbolic_functions_leaves_an_ifunc_preemptible() {
    check_preemptible_ifunc(&["-Wl,-Bsymbolic-functions"]);
}

fn check_preemptible_ifunc(flags: &[&str]) {
    let Some(t) = TestDir::x86_64() else { return };
    let lib_src = write_fixture(
        t.path("l.c"),
        "static int triple(int x) { return x * 3; }\n\
         static void *pick(void) { void *p = (void *)(triple); __asm__(\"\" : \"+r\"(p)); return p; }\n\
         int f(int) __attribute__((ifunc(\"pick\")));\n\
         int g(int x) { return f(x) + 1; }\n\
         int (*address_of_f(void))(int) { return f; }\n",
    );
    let library = t.path("libifunc_export.so");
    with_bald("gcc", &t)
        .args(["-O2", "-fPIC", "-shared"])
        .args(flags)
        .arg("-o")
        .arg(&library)
        .arg(&lib_src)
        .checked_output();
    let main_src = write_fixture(
        t.path("main.c"),
        "#include <stdio.h>\n\
         int f(int); int g(int); int (*address_of_f(void))(int);\n\
         int main(void) { int (*p)(int) = f;\n\
         printf(\"%d %d %d %d\\n\", f(2), g(2), p(3), p == address_of_f()); return 0; }\n",
    );
    let program = t.path("main");
    with_bald("gcc", &t)
        .args(["-O2", "-o"])
        .arg(&program)
        .arg(&main_src)
        .arg(&library)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .checked_output();
    let output = run(&program);
    assert_eq!(String::from_utf8_lossy(&output.stdout), "6 7 9 1\n", "{output:?}");
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
    assert!(symbols.lines().any(|line| line.ends_with(" f") && line.contains(" IFUNC ")), "{symbols}");
}

#[test]
fn symbolic_functions_keeps_ifunc_data_words_symbolic() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let src = write_fixture(
        t.path("word.c"),
        "static int impl(int x){return x*11;} static void *res(void){return impl;} int ifn(int) __attribute__((ifunc(\"res\"))); int (*ifn_dptr)(int)=ifn;\n",
    );
    let library = t.path("libword.so");
    with_bald("gcc", &t)
        .args(["-O2", "-fPIC", "-shared", "-Wl,-Bsymbolic-functions"])
        .arg(&src)
        .arg("-o")
        .arg(&library)
        .checked_as("link IFUNC word");
    let relocs = readelf_stdout(&["-rW"], &library);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_64") && line.contains("ifn")), "{relocs}");
    assert!(!relocs.contains("IRELATIVE"), "{relocs}");
}

#[test]
fn symbolic_functions_splits_ifunc_got_and_data_binding() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let src = write_fixture(
        t.path("mixed.c"),
        "static int impl(int x){return x*11;} static void *res(void){return impl;} int ifn(int) __attribute__((ifunc(\"res\"))); int (*ifn_dptr)(int)=ifn; int (*get(void))(int){return ifn;}\n",
    );
    let library = t.path("libmixed.so");
    with_bald("gcc", &t)
        .args(["-O2", "-fPIC", "-shared", "-Wl,-Bsymbolic-functions"])
        .arg(&src)
        .arg("-o")
        .arg(&library)
        .checked_as("link mixed IFUNC references");
    let relocs = readelf_stdout(&["-rW"], &library);
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_64") && line.contains("ifn")), "{relocs}");
    assert_eq!(relocs.matches("IRELATIVE").count(), 1, "{relocs}");
}
