#![cfg(not(windows))]
//! Data bounds a shared library reads through `.dynsym` must still cover
//! data a relink moves.
use bald_test_support_base::elf_core::{TestDir, output_ok, run};
use bald_test_support_elf::elf_harness::driver;

#[test]
fn shared_library_reads_of_bss_bounds_cover_grown_bss() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let scan = t.path("scan.c");
    std::fs::write(
        &scan,
        "extern char __bss_start[] __attribute__((weak)), _end[] __attribute__((weak));\n\
         int in_bss(void *p) { return (char *)p >= __bss_start && (char *)p < _end; }\n",
    )
    .unwrap();
    let library = t.path("libscan.so");
    output_ok(
        std::process::Command::new("cc").args(["-shared", "-fPIC", "-o"]).arg(&library).arg(&scan),
        "scan library",
    );
    let main = t.obj(
        "main.c",
        "extern int counter[]; int bump(void); int in_bss(void *);\n\
         int main(void) { return bump() * 10 + in_bss(counter); }\n",
        &["-O1"],
    );
    let link = |edit: &str, cache: &std::path::Path| {
        let object = t.path("edit.o");
        let source = t.path("edit.c");
        std::fs::write(&source, edit).unwrap();
        output_ok(std::process::Command::new("cc").args(["-c", "-O1", "-o"]).arg(&object).arg(&source), "edit");
        let exe = t.path("out");
        output_ok(
            driver(&t, "cc")
                .args(["-no-pie", "-Wl,--incremental,--no-fork"])
                .arg(&main)
                .arg(&object)
                .arg(&library)
                .arg(format!("-Wl,-rpath,{}", t.path("").display()))
                .arg("-o")
                .arg(&exe)
                .env("BALD_CACHE", cache),
            "incremental link",
        );
        run(&exe).status.code()
    };
    let cache = t.path("cache");
    assert_eq!(link("int counter[4]; int bump(void) { return ++counter[0]; }", &cache), Some(11));
    // The array outgrows its slot, so a re-placement would move it out of
    // the old [__bss_start, _end) the library binds to.
    assert_eq!(link("int counter[400]; int bump(void) { return counter[0] += 2; }", &cache), Some(21));
    assert_eq!(link("int counter[400]; int bump(void) { return counter[0] += 2; }", &t.path("cold")), Some(21));
}
