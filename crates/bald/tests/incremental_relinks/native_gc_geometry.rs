//! Whole reachability/folding plans survive unrelated native data geometry.
//! ELF marks sections afresh on every full link (retaining its closure cost
//! more than marking), so there only the relinked outputs are compared.
use bald_test_support_incremental::{cache, checked};
use std::path::Path;
use std::process::Command;
fn link(dir: &Path, pe: bool, fresh: bool) -> String {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_bald"));
    cmd.current_dir(dir).args(["--no-fork", "--threads=1", "--stats"]);
    if pe {
        cmd.args([
            "/incremental",
            "/release",
            if std::fs::read(dir.join("input.o")).unwrap().starts_with(&[0x4c, 0x01]) {
                "/entry:_entry"
            } else {
                "/entry:entry"
            },
            "/subsystem:console",
            "/nodefaultlib",
            "/timestamp:0",
            "/opt:ref,icf",
        ]);
    } else {
        cmd.args(["--incremental", "--gc-sections", "--icf=all", "--build-id=none", "-e", "entry"]);
    }
    checked(cmd.args(["input.o", "-o", if fresh { "scratch/out" } else { "out" }]).env("BALD_CACHE", cache(dir, fresh)))
}
fn run(triple: &str, pe: bool) {
    check_geometry(triple, pe, false);
    if pe {
        check_geometry(triple, pe, true);
    }
}
fn check_geometry(triple: &str, pe: bool, dense: bool) {
    // A bank of pointers to the same symbol adds edges without changing
    // the reachable code or the independent edge to extra.
    let pointers = if dense { format!("int *refs[] = {{{}}};", "values,".repeat(64)) } else { String::new() };
    let tmp = bald_test_support_incremental::fixture();
    let dir = tmp.path();
    for (step, (size, value, multiplier, edge)) in
        [(2, 7, 3, false), (16, 7, 3, false), (32, 9, 3, false), (32, 9, 4, false), (32, 9, 4, true), (2, 7, 3, false)]
            .into_iter()
            .enumerate()
    {
        bald_test_support_incremental::clang_object(
            dir,
            "input",
            "c",
            format!(
                "int values[{size}]={{{value},9}}; {pointers} int extra=19; __attribute__((noinline)) int first(int x){{return x*3;}} __attribute__((noinline)) int second(int x){{return x*{multiplier};}} int entry(void){{return first(values[0])+second(values[1]){};}}",
                if edge { "+extra" } else { "" }
            ),
            &["-target", triple, "-O1", "-ffunction-sections", "-fdata-sections"],
        );
        let log = link(dir, pe, false);
        if pe && !dense {
            assert!(!log.contains("incremental gc:"), "{triple}, step={step}: {log}");
        }
        if dense && (step == 1 || step == 2 || step == 3 || step == 5) {
            assert!(log.contains("incremental gc: reused 1 groups, rebuilt 0 groups"), "{triple}, step={step}: {log}");
        }
        if pe && (step == 1 || step == 2 || step == 5) {
            assert!(log.contains("incremental icf: reused 1 groups, rebuilt 0 groups"), "{log}");
        }
        if dense && step == 4 {
            assert!(
                log.contains("incremental gc: reused 0 groups, rebuilt 1 groups"),
                "changed graph must miss: {log}"
            );
        }
        if pe && step == 3 {
            assert!(
                log.contains("incremental icf: reused 0 groups, rebuilt 1 groups"),
                "changed candidate must miss: {log}"
            );
        }
        link(dir, pe, true);
        // A re-placed ELF image is the scratch link's to the loader, not
        // byte for byte: it has patch segments.
        if log.contains("replace-link") {
            bald_test_support_incremental::loader_view::assert_loads_like(&dir.join("out"), &dir.join("scratch/out"));
            continue;
        }
        bald_test_support_incremental::assert_scratch(dir);
    }
}
#[test]
#[cfg(target_os = "linux")]
fn elf_gc_ignores_data_geometry() {
    run("x86_64-linux-gnu", false);
}
#[test]
fn elf32_gc_ignores_data_geometry() {
    run("i386-linux-gnu", false);
}
#[test]
fn elf_big_endian_gc_ignores_data_geometry() {
    run("aarch64_be-linux-gnu", false);
}
#[test]
fn pe_x64_gc_and_icf_ignore_data_geometry() {
    run("x86_64-pc-windows-msvc", true);
}
#[test]
fn pe_arm64_gc_and_icf_ignore_data_geometry() {
    run("aarch64-pc-windows-msvc", true);
}
#[test]
fn pe_i386_gc_and_icf_ignore_data_geometry() {
    run("i686-pc-windows-msvc", true);
}
