#![cfg(unix)]
use bald_test_support_base::bald_executable;
use bald_test_support_macho::lld_pairs::{Image, LldPairs};
use bald_test_support_macho::macho::have_tools;
use std::path::{Path, PathBuf};
use std::process::Output;

/// An incremental macOS 11 dylib link of `inputs` into `out`, cached in the
/// scratch directory.
fn incremental(t: &LldPairs, arch: &str, out: &Path, inputs: &[&Path], flags: &[&str]) -> Output {
    std::process::Command::new(bald_executable())
        .args(["--no-fork", "--threads=1", "-arch", arch, "-platform_version", "macos", "11.0", "11.0", "-dylib"])
        .arg("-o")
        .arg(out)
        .args(flags)
        .args(inputs)
        .env("BALD_CACHE", t.path("cache"))
        .output()
        .unwrap()
}

fn incremental_ok(t: &LldPairs, arch: &str, out: &Path, inputs: &[&Path], flags: &[&str]) -> String {
    let output = incremental(t, arch, out, inputs, flags);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "{arch} {flags:?}:\n{stderr}");
    stderr
}

/// Assemble `source` into `<arch>-<name>.o`, the same object each time.
fn edit(t: &LldPairs, arch: &str, name: &str, source: &str) -> PathBuf {
    t.md.compile(&["clang", "-target", &format!("{arch}-apple-macos11")], &format!("{arch}-{name}.s"), source, &[])
}

/// A changed object's new public names obey the same export roots during a
/// localized patch as during the initial full link.
#[test]
fn patched_public_names_obey_the_export_list() {
    let Some(t) = have_tools().then(LldPairs::new) else {
        eprintln!("skipping: needs clang and llvm-objdump, llvm-nm and llvm-dwarfdump");
        return;
    };
    let flags = ["--incremental", "--stats", "-adhoc_codesign", "-dead_strip", "-exported_symbol", "_api*"];
    for arch in ["arm64", "x86_64"] {
        let out = t.path(&format!("incremental-{arch}.dylib"));
        let padding = t.asm(arch, ".text\n.globl _api_padding\n_api_padding:.space 65536\n.subsections_via_symbols\n");
        let compile = |source| edit(&t, arch, "edit", source);
        let obj = compile(".text\n.globl _api\n_api:ret\n.subsections_via_symbols\n");
        incremental_ok(&t, arch, &out, &[&padding, &obj], &flags);
        compile(".text\n.globl _api,_api_new,_hidden\n_api:ret\n_api_new:ret\n_hidden:ret\n.subsections_via_symbols\n");
        let log = incremental_ok(&t, arch, &out, &[&padding, &obj], &flags);
        let image = Image::read(&out);
        assert!(image.has("_api_new") && !image.has("_hidden"), "{arch}");
        assert!(log.contains("patch-link:"), "{arch}: {log}");
    }
}

/// A staged failure may restore the previous valid output (Darwin needs
/// fresh inodes); in-place reuse may remove it instead.
#[test]
fn a_patch_dropping_an_explicit_export_fails_without_publishing_changed_bytes() {
    let Some(t) = have_tools().then(LldPairs::new) else {
        eprintln!("skipping: needs clang and llvm-objdump, llvm-nm and llvm-dwarfdump");
        return;
    };
    let flags = ["--incremental", "-exported_symbol", "_api"];
    for arch in ["arm64", "x86_64"] {
        let out = t.path(&format!("required-{arch}.dylib"));
        let padding = t.asm(arch, ".text\n.globl _padding\n_padding:.space 65536\n");
        let compile = |source| edit(&t, arch, "edit-export", source);
        let obj = compile(".text\n.globl _api\n_api:ret\n");
        incremental_ok(&t, arch, &out, &[&padding, &obj], &flags);
        let previous = bald_test_support_incremental::read_output(&out).unwrap();
        compile(".text\n.globl _other\n_other:ret\n");
        let output = incremental(&t, arch, &out, &[&padding, &obj], &flags);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("_api"), "{arch}:\n{stderr}");
        if out.exists() {
            assert!(
                bald_test_support_incremental::read_output(&out).unwrap() == previous,
                "{arch}: a failed link published changed bytes"
            );
        }
    }
}

/// rustc writes a cdylib's `-exported_symbols_list` to a fresh
/// `rustcXXXXXX` directory each link and deletes it after, so the argument
/// changed on every link and no edit patched. The list counts by its
/// contents: an unchanged list keeps relinks incremental, a changed one
/// links in full.
#[test]
fn rustc_export_lists_in_fresh_directories_keep_patching() {
    let Some(t) = have_tools().then(LldPairs::new) else {
        eprintln!("skipping: needs clang and llvm-objdump, llvm-nm and llvm-dwarfdump");
        return;
    };
    let arch = "arm64";
    let out = t.path("rustc-list.dylib");
    let padding = t.asm(arch, ".text\n.globl _padding\n_padding:.space 65536\n.subsections_via_symbols\n");
    let compile = |value: u32| {
        edit(
            &t,
            arch,
            "rustc-list",
            &format!(".text\n.globl _api\n_api: mov w0,#{value}\nret\n.subsections_via_symbols\n"),
        )
    };
    let link = |temporary: &str, list: &str| {
        let path = t.path(temporary).join("list");
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, list).unwrap();
        let list = path.to_str().unwrap();
        let obj = t.path(&format!("{arch}-rustc-list.o"));
        let log = incremental_ok(
            &t,
            arch,
            &out,
            &[&padding, &obj],
            &["--incremental", "--stats", "-exported_symbols_list", list],
        );
        std::fs::remove_dir_all(path.parent().unwrap()).unwrap();
        log
    };
    compile(1);
    link("rustcAAAAAA", "_api\n");
    assert!(link("rustcBBBBBB", "_api\n").contains("null-link:"));
    compile(2);
    let log = link("rustcCCCCCC", "_api\n");
    assert!(log.contains("patch-link:"), "{log}");
    let external = |name: &str| {
        let image = std::fs::read(&out).unwrap();
        let symbols = bald_test_support_macho::image::symbol_table(&image);
        symbols.iter().any(|symbol| symbol.name == name && symbol.n_type & 0xe1 == 1)
    };
    assert!(external("_api") && !external("_padding"));
    let log = link("rustcDDDDDD", "_api\n_padding\n");
    assert!(!log.contains("patch-link:") && !log.contains("null-link:"), "{log}");
    assert!(external("_padding"));
}

/// `-export_dynamic` (clang's `-rdynamic` on Darwin) makes an executable's
/// globals roots, as a dylib's and a bundle's already are: there it changes
/// nothing, and an edit still patches. (For executables see `unseen_functions`.)
#[test]
fn export_dynamic_dylibs_and_bundles_keep_patching() {
    let Some(t) = have_tools().then(LldPairs::new) else {
        eprintln!("skipping: needs clang and llvm-objdump, llvm-nm and llvm-dwarfdump");
        return;
    };
    let source = |value: u32| {
        format!(".text\n.globl _api,_helper\n_api:mov w0, #{value}\nret\n_helper:ret\n.subsections_via_symbols\n")
    };
    for kind in ["-dylib", "-bundle"] {
        let out = t.path(&format!("export-dynamic{kind}"));
        let flags = ["--incremental", "--stats", "-export_dynamic", kind];
        let obj = edit(&t, "arm64", "export-dynamic", &source(1));
        let link = || {
            let output = std::process::Command::new(bald_executable())
                .args(["--no-fork", "--threads=1", "-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"])
                .arg("-o")
                .arg(&out)
                .args(flags)
                .arg(&obj)
                .env("BALD_CACHE", t.path(&format!("cache{kind}")))
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{kind}:\n{stderr}");
            stderr
        };
        link();
        link();
        edit(&t, "arm64", "export-dynamic", &source(2));
        let log = link();
        assert!(log.contains("patch-link:"), "{kind}: {log}");
        let image = Image::read(&out);
        assert!(image.has("_api") && image.has("_helper"), "{kind}");
    }
}
