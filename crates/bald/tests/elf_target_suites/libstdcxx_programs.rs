//! C++ with g++ and libstdc++ on the targets whose own suites link C only:
//! exceptions, RTTI, `thread_local` and inline statics, in one image and
//! across a shared library.

use bald_test_support_base::bald_executable;
use bald_test_support_base::cross::{Cross, Ld};
use bald_test_support_base::elf_tools::available;
use bald_test_support_base::fs::make_file_link;

fn check(prefix: &'static str, qemu: &'static str, sysroot: &'static str, flags: &[&str]) {
    let Some(t) = Cross::glibc::<false>(prefix, &[qemu], sysroot, "skipping: no cross toolchain, sysroot or qemu")
    else {
        return;
    };
    let Some(cxx) = ["g++", "g++-13"].into_iter().find(|cxx| available(&format!("{prefix}{cxx}"))) else {
        eprintln!("skipping: no {prefix}g++");
        return;
    };
    t.write("lib.cc", include_str!("../fixtures/glibc/cxx_lib.cc"));
    t.write("main.cc", include_str!("../fixtures/glibc/cxx_main.cc"));
    let run = |args: &[&str]| t.ok(cxx, Ld::Bald, &[flags, args].concat());
    run(&["-O2", "-fPIC", "-ffunction-sections", "-c", "lib.cc", "main.cc"]);
    run(&["-static", "main.o", "lib.o", "-o", "static"]);
    t.expect("static", "ok\n");
    // LLD mode checks where each relocation of .eh_frame lies, so also the
    // marker at its end.
    if flags.contains(&"-mrelax") {
        make_file_link(bald_executable(), t.path("bdir/ld.lld")).unwrap();
        // The driver would pass on `-relax`, a spelling that LLD refuses.
        t.ok(cxx, Ld::Bald, &["-fuse-ld=lld", "-static", "main.o", "lib.o", "-o", "static-lld"]);
        t.expect("static-lld", "ok\n");
    }
    run(&["-shared", "lib.o", "-o", "libcxx.so"]);
    for (name, args) in [("fixed", &["-no-pie"][..]), ("pie", &["-pie", "-Wl,--gc-sections"][..])] {
        run(&[args, &["main.o", "-L.", "-lcxx", "-o", name]].concat());
        t.expect(name, "ok\n");
    }
    run(&["-r", "-nostdlib", "main.o", "lib.o", "-o", "partial.o"]);
    run(&["partial.o", "-o", "relinked"]);
    t.expect("relinked", "ok\n");
    // Frames of non-PIC code name their personality routine by address,
    // which the loader fills in. SPARC code cannot be relocated that way.
    if qemu != "qemu-sparc64-static" {
        run(&["-O2", "-fno-pic", "-c", "lib.cc", "main.cc"]);
        run(&["-pie", "main.o", "lib.o", "-o", "absolute"]);
        t.expect("absolute", "ok\n");
    }
}

#[test]
fn m68k_programs_run() {
    check("m68k-linux-gnu-", "qemu-m68k-static", "/usr/m68k-linux-gnu", &[]);
}

#[test]
fn sparc64_programs_run() {
    check("sparc64-linux-gnu-", "qemu-sparc64-static", "/usr/sparc64-linux-gnu", &[]);
}

#[test]
fn sh4_programs_run() {
    check("sh4-linux-gnu-", "qemu-sh4-static", "/usr/sh4-linux-gnu", &[]);
}

/// `as --relax` leaves `R_SH_ALIGN` markers in `.eh_frame` too.
#[test]
fn sh4_programs_assembled_for_relaxation_run() {
    check("sh4-linux-gnu-", "qemu-sh4-static", "/usr/sh4-linux-gnu", &["-mrelax"]);
}
