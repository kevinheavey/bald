use crate::wasm_relinked::Relinked;
use bald_test_support_incremental::{cache, checked};
use bald_test_support_wasm_objects::NO_REPLACE;
use std::path::Path;
use std::process::Command;
fn compile(dir: &Path, wide: bool, name: &str, source: &str, c: bool) {
    let input = format!("{name}.{}", if c { "c" } else { "s" });
    std::fs::write(dir.join(&input), source).unwrap();
    checked(Command::new("clang").current_dir(dir).args([
        "-target",
        if wide { "wasm64" } else { "wasm32" },
        "-O1",
        "-c",
        &input,
        "-o",
        &format!("{name}.o"),
    ]));
}
fn link(dir: &Path, wide: bool, fresh: bool, partial: bool) -> String {
    link_with(dir, wide, fresh, partial, &[])
}
fn link_with(dir: &Path, wide: bool, fresh: bool, partial: bool, extra: &[&str]) -> String {
    let mut command = crate::support::bald_in(dir);
    command.args(["-flavor", "wasm", "--threads=1", "--incremental", "--stats", "--no-entry", "--export=run"]);
    command.args(["-m", if wide { "wasm64" } else { "wasm32" }]);
    if partial {
        command.arg("-r");
    }
    command.args(extra);
    checked(
        command
            .args(["fixed.o", "edit.o", "-o", if fresh { "scratch/out" } else { "out" }])
            .env("BALD_CACHE", cache(dir, fresh)),
    )
}
fn data_geometry(wide: bool, partial: bool) {
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(dir, wide, "fixed", "extern int values[]; int run(void){return values[0];}", true);
    // A partial link refuses --wrap, and is never re-placed.
    let extra: &[&str] = if partial { &[] } else { &[NO_REPLACE] };
    for size in [2, 32, 64, 2] {
        compile(dir, wide, "edit", &format!("int values[{size}]={{7,9}};"), true);
        link_with(dir, wide, false, partial, extra);
        link_with(dir, wide, true, partial, extra);
        bald_test_support_incremental::assert_scratch(dir);
    }
}
#[test]
fn wasm32_data_growth_retains_the_gc_closure() {
    data_geometry(false, false);
    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("skipping: node not available");
        return;
    }
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(dir, false, "fixed", "extern int values[]; int run(void){return values[0]*10+values[1];}", true);
    let mut relinked = Relinked::default();
    for (size, first) in [(2, 7), (32, 7), (64, 5), (2, 6), (1, 4), (2, 7)] {
        compile(dir, false, "edit", &format!("int values[{size}]={{{first}}};int spare={size};"), true);
        let log = link(dir, false, false, false);
        link(dir, false, true, false);
        relinked.check(&dir.join("out"), &dir.join("scratch/out"), &log, "e.run()");
    }
    assert!(relinked.replaced > 0);
}
#[test]
fn wasm64_data_growth_retains_the_gc_closure() {
    data_geometry(true, false);
}
#[test]
fn wasm32_partial_data_growth_remains_fresh_equivalent() {
    data_geometry(false, true);
}
#[test]
fn wasm64_partial_data_growth_remains_fresh_equivalent() {
    data_geometry(true, true);
}
fn relocated_edges(wide: bool) {
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(dir, wide, "fixed", "int target(void){return 7;} int spare(void){return 9;}", true);
    for (step, (padding, target)) in
        [(0, "target"), (128, "target"), (128, "spare"), (0, "target")].into_iter().enumerate()
    {
        compile(
            dir,
            wide,
            "edit",
            &format!(
                ".functype target () -> (i32)\n.functype spare () -> (i32)\n.functype run () -> (i32)\n.section .text.run,\"\",@\n.globl run\nrun:\n.functype run () -> (i32)\n.rept {padding}\nnop\n.endr\ncall {target}\nend_function\n"
            ),
            false,
        );
        // Removing only the image asks for a fresh plan with independently
        // proven retained planning results, rather than the CODE patch path.
        if step > 0 {
            std::fs::remove_file(dir.join("out")).unwrap();
        }
        link(dir, wide, false, false);
        link(dir, wide, true, false);
        bald_test_support_incremental::assert_scratch(dir);
    }
}
#[test]
fn wasm32_moved_relocations_retain_gc_but_new_targets_invalidate_it() {
    relocated_edges(false);
}
#[test]
fn wasm64_moved_relocations_retain_gc_but_new_targets_invalidate_it() {
    relocated_edges(true);
}
