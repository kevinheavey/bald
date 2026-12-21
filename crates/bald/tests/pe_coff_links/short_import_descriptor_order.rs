use crate::support::imported_dlls;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{uncached, write_fixture};
use bald_test_support_pe::pe::{P, has, run};
use std::path::PathBuf;
use std::process::Command;

/// A short-format (LLVM / MSVC `lib.exe`) import library for `dll`.
fn short_import_library(t: &P, dll: &str, export: &str, archive: &str) -> PathBuf {
    let def = write_fixture(t.path(&format!("{dll}.def")), format!("LIBRARY {dll}.dll\nEXPORTS\n{export}\n"));
    let library = t.path(archive);
    run(Command::new("llvm-dlltool").args(["-m", "i386:x86-64", "-d"]).arg(&def).arg("-l").arg(&library));
    library
}

/// GNU ld's default PE script collects every `.idata$N` input with
/// `SORT(*)(.idata$N)`, and the import descriptors bfd synthesizes for
/// short-import (ILF) members are archive members like any other, so GNU ld
/// 2.44 orders the import directory by archive path: `libaaa.dll.a` (zeta.dll)
/// before `libzzz.dll.a` (alpha.dll) whatever their command-line order, also
/// when a dlltool-style (long-format) library sits between them.
#[test]
fn gnu_short_import_descriptors_follow_archive_name_order() {
    bald_test_support_host_tools::skip_unless!(
        has("llvm-mc") && has("llvm-readobj") && has("llvm-dlltool"),
        "skipping: llvm-mc, llvm-readobj or llvm-dlltool missing"
    );
    let t = P::new();
    let zeta = short_import_library(&t, "zeta", "zeta_v", "libaaa.dll.a");
    let alpha = short_import_library(&t, "alpha", "alpha_v", "libzzz.dll.a");
    let object =
        t.assemble("start", "x86_64-w64-mingw32", ".text\n.globl start\nstart:\ncallq zeta_v\ncallq alpha_v\nretq\n");
    bald_as(t.dir.path(), "x86_64-w64-mingw32-ld");
    for (out, libraries) in [("one.exe", [&alpha, &zeta]), ("two.exe", [&zeta, &alpha])] {
        let image = t.path(out);
        run(uncached(t.path("x86_64-w64-mingw32-ld"))
            .args(["-m", "i386pep", "-e", "start", "-o"])
            .arg(&image)
            .arg(&object)
            .args(libraries));
        // GNU ld 2.44: zeta.dll (libaaa.dll.a) first for both orders.
        assert_eq!(
            imported_dlls(&image),
            ["zeta.dll", "alpha.dll"],
            "GNU ld sorts short-import descriptors by archive name ({out})"
        );
    }
    // Retained non-UTF8 path spellings must sort by their native bytes too.
    // (Windows file names are UTF-16 and APFS refuses non-UTF-8 ones.)
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::ffi::OsStringExt;
        let native = alpha.parent().unwrap().join(std::ffi::OsString::from_vec(b"\xffalpha.a".to_vec()));
        std::fs::rename(&alpha, &native).unwrap();
        let image = t.path("native.exe");
        run(uncached(t.path("x86_64-w64-mingw32-ld"))
            .args(["-e", "start", "-o"])
            .arg(&image)
            .arg(&object)
            .arg(&native)
            .arg(&zeta));
        assert_eq!(imported_dlls(&image), ["zeta.dll", "alpha.dll"]);
    }
}

#[test]
fn gnu_mixed_import_descriptors_follow_archive_name_order() {
    bald_test_support_host_tools::skip_unless!(
        has("llvm-mc") && has("llvm-readobj") && has("llvm-dlltool"),
        "skipping: llvm-mc, llvm-readobj or llvm-dlltool missing"
    );
    let t = P::new();
    let zeta = short_import_library(&t, "zeta", "zeta_v", "libaaa.dll.a");
    let alpha = short_import_library(&t, "alpha", "alpha_v", "libzzz.dll.a");
    let linker = bald_as(t.dir.path(), "x86_64-w64-mingw32-ld");
    let beta_object = t.assemble(
        "beta",
        "x86_64-w64-mingw32",
        ".text\n.def beta_v; .scl 2; .type 32; .endef\n.globl beta_v\nbeta_v:\nretq\n",
    );
    let beta = t.path("libmmm.dll.a");
    run(uncached(&linker)
        .args(["--shared", "-e0", "-o"])
        .arg(t.path("beta.dll"))
        .arg("--out-implib")
        .arg(&beta)
        .arg(&beta_object));
    let object = t.assemble(
        "start",
        "x86_64-w64-mingw32",
        ".text\n.globl start\nstart:\ncallq zeta_v\ncallq alpha_v\ncallq beta_v\nretq\n",
    );
    for (out, libraries) in [("one.exe", [&alpha, &beta, &zeta]), ("two.exe", [&zeta, &beta, &alpha])] {
        let image = t.path(out);
        run(uncached(&linker).args(["-e", "start", "-o"]).arg(&image).arg(&object).args(libraries));
        assert_eq!(imported_dlls(&image), ["zeta.dll", "beta.dll", "alpha.dll"]);
    }
}

/// Within one DLL, `SORT(*)(.idata$N)` keeps GNU ld's archive member order
/// for the ILF lookup entries, also when a dlltool-style library makes the
/// table mixed: GNU ld 2.41 lists `zb` before `za` here, as the `.def`
/// (and so the archive) lists them.
#[test]
fn gnu_mixed_short_imports_keep_member_order_within_a_dll() {
    bald_test_support_host_tools::skip_unless!(
        has("llvm-mc") && has("llvm-readobj") && has("llvm-dlltool"),
        "skipping: llvm-mc, llvm-readobj or llvm-dlltool missing"
    );
    let t = P::new();
    let zeta = short_import_library(&t, "zeta", "zb\nza", "libzeta.dll.a");
    let linker = bald_as(t.dir.path(), "x86_64-w64-mingw32-ld");
    let beta_object = t.assemble(
        "beta",
        "x86_64-w64-mingw32",
        ".text\n.def beta_v; .scl 2; .type 32; .endef\n.globl beta_v\nbeta_v:\nretq\n",
    );
    let beta = t.path("libbeta.dll.a");
    run(uncached(&linker)
        .args(["--shared", "-e0", "-o"])
        .arg(t.path("beta.dll"))
        .arg("--out-implib")
        .arg(&beta)
        .arg(&beta_object));
    let calls = ".text\n.globl start\nstart:\ncallq za\ncallq zb\n";
    let short = t.assemble("short", "x86_64-w64-mingw32", &format!("{calls}retq\n"));
    let mixed = t.assemble("mixed", "x86_64-w64-mingw32", &format!("{calls}callq beta_v\nretq\n"));
    for (out, object, libraries) in [("short.exe", &short, vec![&zeta]), ("mixed.exe", &mixed, vec![&zeta, &beta])] {
        let image = t.path(out);
        run(uncached(&linker).args(["-e", "start", "-o"]).arg(&image).arg(object).args(libraries));
        let imports = bald_test_support_pe::pe::readobj(&["--coff-imports"], &image);
        let symbols: Vec<_> = imports.lines().filter_map(|line| line.trim().strip_prefix("Symbol: z")).collect();
        assert_eq!(symbols, ["b (0)", "a (0)"], "{out}: {imports}");
    }
}
