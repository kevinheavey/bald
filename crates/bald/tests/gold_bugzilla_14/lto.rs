//! GCC LTO plugin links and incremental relinks driven through gcc.

use super::*;

/// Can gcc build LTO objects that Bald's plugin support will claim?
fn lto_fixture() -> Option<Fixture> {
    let f = Fixture::native(&["gcc"])?;
    let plugin = f.stdout("gcc", &["-print-prog-name=liblto_plugin.so"]);
    if !std::path::Path::new(plugin.trim()).exists() {
        eprintln!("skipping: gcc has no liblto_plugin.so");
        return None;
    }
    Some(f)
}

/// Gold PR 24290: `__builtin_cpu_supports` in LTO code references
/// `__cpu_model` from libgcc.a, which only appears after LTO; gold reported
/// "undefined reference to `__cpu_model`". The link must pull the archive
/// member in for the LTO-generated reference.
#[test]
fn pr_24290_lto_reference_to_libgcc_cpu_model() {
    let Some(f) = lto_fixture() else { return };
    f.write("cpu.c", "int main() { return __builtin_cpu_supports(\"avx2\") ? 0 : 0; }\n");
    f.driver_link_ok("gcc", &["-flto", "-O2", "cpu.c", "-o", "cpu"]);
    assert_eq!(f.exec("cpu").status.code(), Some(0));
}

/// Gold PR 24415: `-Wl,--wrap=read` with GCC LTO failed to link with gold
/// (the plugin's IR reference to `read` was not wrapped). The call in LTO
/// code must reach `__wrap_read`.
#[test]
fn pr_24415_wrap_with_lto() {
    let Some(f) = lto_fixture() else { return };
    f.write(
        "t.c",
        "#include <stdio.h>\n#include <unistd.h>\n\
         ssize_t __wrap_read(int fd, void *buffer, size_t count) {\n\
           printf(\"%s\\n\", (char*)buffer);\n  return fd + count;\n}\n\
         int main() {\n  char buf[8] = \"abc\";\n  int i = read(1, buf, 5);\n  printf(\"%i\\n\", i);\n  return i == 6 ? 0 : 1;\n}\n",
    );
    for level in ["-O1", "-O2", "-O3"] {
        f.driver_link_ok("gcc", &["-U_FORTIFY_SOURCE", "-w", "-flto", level, "t.c", "-Wl,--wrap=read", "-o", "t"]);
        let out = f.exec("t");
        assert_eq!(out.status.code(), Some(0), "{level}: {}", stderr(&out));
        assert_eq!(stdout(&out), "abc\n6\n", "{level}");
    }
}

/// Gold PR 25176: symbols named by `-init`/`-fini` were not reported to the
/// LTO plugin as referenced from outside, so the plugin dropped them and
/// DT_INIT/DT_FINI ended up 0 (gold's executable then crashed). The
/// functions must survive LTO and DT_INIT/DT_FINI must point at them.
#[test]
fn pr_25176_lto_keeps_init_and_fini_functions() {
    let Some(f) = lto_fixture() else { return };
    f.gcc(
        "ini.c",
        "#include <stdio.h>\n\
         void my_init(void) { puts(\"init ran\"); }\n\
         void my_fini(void) { puts(\"fini ran\"); }\n\
         int main(void) { puts(\"main\"); return 0; }\n",
        &["-O2", "-flto"],
    );
    f.driver_link_ok("gcc", &["-O2", "-flto", "ini.o", "-Wl,-init=my_init", "-Wl,-fini=my_fini", "-o", "ini"]);
    let dynamic = f.readelf(&["-d"], "ini");
    let tag = |name: &str| {
        dynamic
            .lines()
            .find(|l| l.contains(&format!("({name})")))
            .and_then(|l| u64::from_str_radix(l.split_whitespace().last()?.trim_start_matches("0x"), 16).ok())
    };
    let init = f.symbol("ini", "my_init").expect("my_init was dropped");
    let fini = f.symbol("ini", "my_fini").expect("my_fini was dropped");
    assert_eq!(tag("INIT"), Some(init), "{dynamic}");
    assert_eq!(tag("FINI"), Some(fini), "{dynamic}");
    let out = f.exec("ini");
    assert_eq!(out.status.code(), Some(0), "{:?} {}", out.status, stderr(&out));
    assert!(stdout(&out).contains("main"));
}

/// Gold PR 24123: an incremental relink in which the new object brought
/// `.rodata.str` merge sections that the previous output did not have (GCC
/// 9 objects) failed with an internal error in `set_section_addresses`.
/// Bald rejects gold's `--incremental-full`/`--incremental-update` and has
/// its own `--incremental`; relinking a changed object with new and longer
/// string literals must give a correct program.
#[test]
fn pr_24123_incremental_relink_with_new_merge_strings() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc(
        "v1.c",
        "#include <stdio.h>\nstatic const char *msgs[] = {\"one\", \"two\"};\n\
         int main(void) { printf(\"%s %s v1\\n\", msgs[0], msgs[1]); return 0; }\n",
        &["-O2", "-fmerge-constants"],
    );
    f.gcc(
        "v2.c",
        "#include <stdio.h>\n\
         static const char *msgs[] = {\"one\", \"two\", \"three and a much longer string literal than before\"};\n\
         int main(void) { printf(\"%s %s %s v2 %d\\n\", msgs[0], msgs[1], msgs[2], 2); return 0; }\n",
        &["-O2", "-fmerge-constants"],
    );
    let expected = [
        ("v1.o", "one two v1\n"),
        ("v2.o", "one two three and a much longer string literal than before v2 2\n"),
        ("v1.o", "one two v1\n"),
    ];
    for (object, output) in expected {
        std::fs::copy(f.path(object), f.path("tmp.o")).unwrap();
        f.driver_link_ok("gcc", &["-no-pie", "-Wl,--incremental", "tmp.o", "-o", "t"]);
        let out = f.exec("t");
        assert_eq!(out.status.code(), Some(0), "{object}: {}", stderr(&out));
        assert_eq!(stdout(&out), output, "after relinking with {object}");
    }
}

/// gcc passes only its own `liblto_plugin.so`, which declines LLVM bitcode.
/// An archive member of clang `-flto` bitcode selected for `f` then has no
/// code to give: GNU ld refuses the archive, and so does Bald, rather than
/// dropping the member and binding `f` to a later library's definition.
#[test]
fn an_llvm_bitcode_member_no_plugin_claims_is_refused_not_skipped() {
    let Some(f) = lto_fixture() else { return };
    if !bald_test_support_gold::have(&["clang"]) {
        eprintln!("skipping: no clang");
        return;
    }
    let bitcode = f.cc("clang", "f.c", "int f(int x) { return x * 3; }\n", &["-O2", "-flto"]);
    let native = f.gcc("g.c", "int f(int x) { return x * 100; }\n", &["-O2"]);
    let main = f.gcc("m.c", "int f(int);\nint main(void) { return f(4) == 12 ? 0 : 1; }\n", &["-O2"]);
    let (libf, libg) = (f.archive("libf.a", &[&bitcode]), f.archive("libg.a", &[&native]));
    let out =
        f.driver_link_bfd("gcc", &[main.as_os_str(), libf.as_os_str(), libg.as_os_str(), "-o".as_ref(), "m".as_ref()]);
    assert!(!out.status.success(), "linked without the bitcode member");
    assert!(
        stderr(&out).contains("libf.a(f.o): LLVM bitcode (LTO) object, but no linker plugin claimed it"),
        "{}",
        stderr(&out)
    );
}
