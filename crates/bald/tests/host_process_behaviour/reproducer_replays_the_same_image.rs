#![cfg(target_os = "linux")]
//! A `--repro` archive replays to the image the original link wrote. The
//! replay's `--chroot` used to skip the debug-information probe that turns
//! the default incremental layout off, so objects without debug information
//! were laid out with incremental slack on replay only. The layout chosen
//! from the environment (`BALD_INCREMENTAL`, GCC's `COLLECT_GCC_OPTIONS`)
//! must reach the replay too, which runs without it: `replay.txt` names it,
//! leaving `response.txt` one the reference linkers read.

use bald_test_support_base::bald_executable;
use std::path::Path;
use std::process::Command;

fn ok(command: &mut Command) {
    let out = command.output().unwrap();
    assert!(out.status.success(), "{command:?}: {}", String::from_utf8_lossy(&out.stderr));
}

fn bald(dir: &Path) -> Command {
    let mut command = Command::new(bald_executable());
    command.current_dir(dir).env("BALD_CACHE", "0").env_remove("BALD_INCREMENTAL").env_remove("COLLECT_GCC_OPTIONS");
    command
}

/// Run the replay's first line, `bald <words>` (these fixtures need no
/// quoting), in `dir` with the environment of an unrelated shell.
fn replay(dir: &Path) {
    let text = std::fs::read_to_string(dir.join("replay.txt")).unwrap();
    let mut words = text.lines().next().unwrap().split_whitespace();
    assert_eq!(words.next(), Some("bald"), "{text}");
    ok(bald(dir).args(words));
}

#[test]
fn a_reproducer_replays_the_original_image() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    std::fs::write(dir.join("main.c"), "int foo(void);\nvoid _start(void) { foo(); }\n").unwrap();
    std::fs::write(dir.join("foo.c"), "int foo(void) { return 1; }\n").unwrap();
    let environments: [&[(&str, &str)]; 4] =
        [&[], &[], &[("BALD_INCREMENTAL", "0")], &[("COLLECT_GCC_OPTIONS", "'-O2' '-flto'")]];
    for (debug, environment) in [&[][..], &["-g"], &["-g"], &["-g"]].into_iter().zip(environments) {
        for name in ["main", "foo"] {
            let compiled = Command::new("clang")
                .current_dir(dir)
                .args(["--target=x86_64-linux-gnu", "-c", &format!("{name}.c"), "-o", &format!("{name}.o")])
                .args(debug)
                .status();
            if !compiled.is_ok_and(|status| status.success()) {
                eprintln!("skipping: clang cannot compile for x86_64-linux-gnu");
                return;
            }
        }
        let _ = std::fs::remove_dir_all(dir.join("replay"));
        std::fs::create_dir(dir.join("replay")).unwrap();
        let mut original = bald(dir);
        original.envs(environment.iter().copied()).args(["--flavor", "ld.lld"]);
        ok(original.args(["main.o", "foo.o", "--reproduce=repro.tar", "-o", "out"]));
        ok(Command::new("tar").current_dir(dir).args(["-xf", "repro.tar", "-C", "replay"]));
        let replayed = dir.join("replay/repro");
        replay(&replayed);
        let original = std::fs::read(dir.join("out")).unwrap();
        let replayed = std::fs::read(replayed.join("out")).unwrap();
        assert!(original == replayed, "{debug:?} {environment:?}: the replay wrote a different image");
    }
}

#[test]
fn a_wasm_reproducer_replays_the_layout_the_environment_chose() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    std::fs::write(dir.join("main.c"), "int main(void) { return 0; }\n").unwrap();
    let compiled =
        Command::new("clang").current_dir(dir).args(["--target=wasm32", "-g", "-c", "main.c", "-o", "main.o"]).status();
    if !compiled.is_ok_and(|status| status.success()) {
        eprintln!("skipping: clang cannot compile for wasm32");
        return;
    }
    for setting in ["0", "1"] {
        let _ = std::fs::remove_dir_all(dir.join("replay"));
        std::fs::create_dir(dir.join("replay")).unwrap();
        let args = ["--no-entry", "--export-all", "main.o", "--reproduce=repro.tar", "-o", "out.wasm"];
        ok(bald(dir).env("BALD_INCREMENTAL", setting).args(["--flavor", "wasm-ld"]).args(args));
        ok(Command::new("tar").current_dir(dir).args(["-xf", "repro.tar", "-C", "replay"]));
        let replayed = dir.join("replay/repro");
        replay(&replayed);
        let original = std::fs::read(dir.join("out.wasm")).unwrap();
        let replayed = std::fs::read(replayed.join("out.wasm")).unwrap();
        assert!(original == replayed, "BALD_INCREMENTAL={setting}: the replay wrote a different module");
    }
}

/// The original build's `--cache` stays out of the reproducer: a replay that
/// kept the absolute path rewrote that build's cache.
#[test]
fn a_reproducer_leaves_the_original_cache_alone() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    std::fs::write(dir.join("main.c"), "void _start(void) {}\n").unwrap();
    let compiled = Command::new("clang")
        .current_dir(dir)
        .args(["--target=x86_64-linux-gnu", "-g", "-c", "main.c", "-o", "main.o"])
        .status();
    if !compiled.is_ok_and(|status| status.success()) {
        eprintln!("skipping: clang cannot compile for x86_64-linux-gnu");
        return;
    }
    let cache = dir.join("build.cache");
    let joined = format!("--cache={}", cache.display());
    for spelling in [&[joined.as_str()][..], &["--cache", cache.to_str().unwrap()]] {
        let _ = std::fs::remove_dir_all(dir.join("replay"));
        std::fs::create_dir(dir.join("replay")).unwrap();
        let mut original = bald(dir);
        // Without --no-fork the cache is written after the link returns.
        original.env_remove("BALD_CACHE").args(["--flavor", "ld.lld", "--no-fork"]).args(spelling);
        ok(original.args(["main.o", "--reproduce=repro.tar", "-o", "out"]));
        let before = std::fs::read(&cache).unwrap();
        ok(Command::new("tar").current_dir(dir).args(["-xf", "repro.tar", "-C", "replay"]));
        let replayed = dir.join("replay/repro");
        let response = std::fs::read_to_string(replayed.join("response.txt")).unwrap();
        assert!(!response.contains("--cache") && !response.contains("build.cache"), "{spelling:?}: {response}");
        let mut replay_command = bald(&replayed);
        replay_command.env_remove("BALD_CACHE").args(["--flavor", "ld.lld", "--no-fork", "@response.txt"]);
        ok(&mut replay_command);
        assert!(std::fs::read(&cache).unwrap() == before, "{spelling:?}: the replay rewrote the original cache");
    }
}
