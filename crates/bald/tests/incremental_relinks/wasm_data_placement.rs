use crate::wasm_relinked::Relinked;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_incremental::{cache, checked, linked_output, scratch_output};
use bald_test_support_wasm_objects::NO_REPLACE;
use std::path::Path;
use std::process::Command;

fn compile(dir: &Path, wide: bool, stem: &str, source: &str) {
    bald_test_support_incremental::clang_object(
        dir,
        stem,
        "c",
        source,
        &["-target", if wide { "wasm64" } else { "wasm32" }, "-O1", "-matomics", "-mbulk-memory"],
    );
}
fn link(dir: &Path, wide: bool, shared: bool, fresh: bool, extra: &[&str]) -> String {
    let mut command = crate::support::bald_in(dir);
    command
        .args([
            "-flavor",
            "wasm",
            "--stats",
            "--incremental",
            "--no-entry",
            "--export=a",
            "--export=b",
            "edit.o",
            "fixed.o",
            "-o",
            if fresh { "scratch/out" } else { "out" },
        ])
        .args(extra)
        .env("BALD_CACHE", cache(dir, fresh));
    command.args(["-m", if wide { "wasm64" } else { "wasm32" }]);
    if shared {
        command.args(["--shared-memory", "--max-memory=131072"]);
    }
    checked(&mut command)
}
/// Edits the in-place patch declines, so that a re-place takes them.
fn re_places(edits: &[&str], compile_edit: &dyn Fn(&Path, &str), fixed: &str, expression: &str) {
    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("skipping: node not available");
        return;
    }
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(dir, false, "fixed", fixed);
    let mut relinked = Relinked::default();
    for edit in edits {
        compile_edit(dir, edit);
        let log = link(dir, false, false, false, &[]);
        link(dir, false, false, true, &[]);
        relinked.check(&dir.join("out"), &dir.join("scratch/out"), &log, expression);
        assert!(link(dir, false, false, false, &[]).contains("null-link"));
    }
    assert!(relinked.replaced > 0);
}

fn strings(wide: bool, shared: bool) {
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(dir, wide, "fixed", "const char *b(void){return \"ple\";}");
    for text in ["apple", "apric", "apple", "ample"] {
        compile(dir, wide, "edit", &format!("const char *a(void){{return \"{text}\";}}"));
        link(dir, wide, shared, false, &[NO_REPLACE]);
        if !wide && Command::new("node").arg("--version").output().is_ok() {
            // Verify the unchanged suffix consumer, independently of byte equality.
            let output = Command::new("node").args(["-e", "const fs=require('fs');const e=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1])),{}).exports;process.stdout.write(Buffer.from(e.memory.buffer,e.b(),3).toString())"])
                .arg(dir.join("out")).checked_output();
            assert_eq!(output.stdout, b"ple");
        }
        link(dir, wide, shared, true, &[NO_REPLACE]);
        bald_test_support_incremental::assert_scratch(dir);
        assert!(link(dir, wide, shared, false, &[NO_REPLACE]).contains("null-link"));
    }
    // A body edit with unchanged pooled bytes still uses the localized patch.
    compile(dir, wide, "edit", "const char *a(void){__asm__(\"nop\");return \"ample\";}");
    assert!(link(dir, wide, shared, false, &[NO_REPLACE]).contains("patch-link"));
    link(dir, wide, shared, true, &[NO_REPLACE]);
    bald_test_support_incremental::assert_scratch(dir);
}
#[test]
fn wasm32_shared_string_edits_preserve_unchanged_suffix_consumers() {
    strings(false, true);
}
#[test]
fn wasm64_shared_string_edits_preserve_unchanged_suffix_consumers() {
    strings(true, true);
}
#[test]
fn wasm32_active_string_edits_preserve_unchanged_suffix_consumers() {
    strings(false, false);
    let source = |dir: &Path, text: &str| {
        compile(dir, false, "edit", &format!("const char *a(void){{return \"{text}\";}}"));
    };
    re_places(
        &["apple", "apric", "apple", "ample"],
        &source,
        "const char *b(void){return \"ple\";}",
        "[e.a(),e.b()].map(p=>{const b=new Uint8Array(e.memory.buffer);let s='';while(b[p])s+=String.fromCharCode(b[p++]);return s})",
    );
}
#[test]
fn module_name_cache_distinguishes_default_and_explicit_empty_names() {
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(dir, false, "edit", "int a(void){return 1;}");
    compile(dir, false, "fixed", "int b(void){return 2;}");
    for flags in [&[][..], &["--soname="][..], &["--soname=out"][..], &[], &["--soname="]] {
        link(dir, false, false, false, flags);
        link(dir, false, false, true, flags);
        bald_test_support_incremental::assert_scratch(dir);
    }
}

fn bss_fixture(wide: bool) -> tempfile::TempDir {
    let temp = bald_test_support_incremental::fixture();
    compile(temp.path(), wide, "fixed", "extern int value; int a(void){return value;} int b(void){return value;}");
    temp
}

fn bss(wide: bool, shared: bool, extra: &[&str], relocated: bool) {
    let temp = bss_fixture(wide);
    let dir = temp.path();
    for (step, value) in [7, 9, 0, 11, 0].into_iter().enumerate() {
        bald_test_support_incremental::clang_object(
            dir,
            "edit",
            "s",
            format!(
                ".section .data.target,\"\",@\n.type target,@object\ntarget: .int32 42\n.size target,4\n.section .bss.value,\"\",@\n.p2align 2\n.globl value\n.type value,@object\nvalue: {}.int32 {value}\n.size value,4\n",
                if relocated { ".int32 target\n" } else { "" }
            ),
            &["-target", if wide { "wasm64" } else { "wasm32" }, "-matomics", "-mbulk-memory"],
        );
        let log = link(dir, wide, shared, false, extra);
        if step == 1 || (step > 0 && (extra != [NO_REPLACE] || relocated)) {
            assert!(log.contains("patch-link"), "{log}");
        }
        link(dir, wide, shared, true, extra);
        assert!(
            linked_output(dir) == scratch_output(dir),
            "wide={wide}, shared={shared}, value={value}, flags={extra:?}: {log}"
        );
        assert!(link(dir, wide, shared, false, extra).contains("null-link"));
    }
}
#[test]
fn zero_fill_transitions_refresh_segments_and_initializers() {
    for wide in [false, true] {
        for shared in [false, true] {
            bss(wide, shared, &[NO_REPLACE], false);
            bss(wide, shared, &["--emit-relocs"], false);
        }
        bss(wide, false, &["-r"], false);
    }
    let source = |dir: &Path, value: &str| {
        let source = format!(
            ".section .data.target,\"\",@\n.type target,@object\ntarget: .int32 42\n.size target,4\n.section .bss.value,\"\",@\n.p2align 2\n.globl value\n.type value,@object\nvalue: .int32 {value}\n.size value,4\n"
        );
        bald_test_support_incremental::clang_object(dir, "edit", "s", source, &["-target", "wasm32"]);
    };
    re_places(
        &["7", "0", "11", "0", "0", "5"],
        &source,
        "extern int value; int a(void){return value;} int b(void){return value;}",
        "[e.a(),e.b()]",
    );
}

#[test]
fn bss_zero_checks_observe_retained_relocation_values() {
    bss(false, true, &[], true);
    bss(false, false, &[], true);
}

#[test]
fn imported_bss_initializers_follow_raw_zero_transitions() {
    for wide in [false, true] {
        let temp = bss_fixture(wide);
        let dir = temp.path();
        for (step, value) in [7, 9, 0, 11, 0].into_iter().enumerate() {
            // The relocation's applied address is nonzero even when every raw
            // byte becomes zero. Imported-memory initializer planning reads raw bytes.
            bald_test_support_incremental::clang_object(
                dir,
                "edit",
                "s",
                format!(
                    ".section .data.target,\"\",@\n.type target,@object\ntarget: .int32 42\n.size target,4\n.section .bss.value,\"\",@\n.p2align 2\n.globl value\n.type value,@object\nvalue: .int32 target\n.int32 {value}\n.size value,8\n"
                ),
                &["-target", if wide { "wasm64" } else { "wasm32" }, "-matomics", "-mbulk-memory"],
            );
            let log = link(dir, wide, false, false, &["--import-memory"]);
            link(dir, wide, false, true, &["--import-memory"]);
            assert!(linked_output(dir) == scratch_output(dir), "wide={wide}, value={value}: {log}");
            if step == 1 {
                assert!(log.contains("patch-link:"), "{log}");
            }
            assert!(link(dir, wide, false, false, &["--import-memory"]).contains("null-link"));
        }
    }
}
