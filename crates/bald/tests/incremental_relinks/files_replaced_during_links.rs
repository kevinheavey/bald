//! Inputs rewritten while a link still records its cache, and outputs that
//! another program replaces under a relink: the next link must notice both.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_drivers::command_in;
use bald_test_support_incremental::{checked, compile, read_output};
use std::fs::File;
use std::os::unix::fs::FileExt as _;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

const MEMBER: usize = 4 << 20;

/// `libm.a`, large enough to be read through its mapping, whose member
/// returns the marker of version 1.
fn archive(dir: &Path, triple: &str) {
    let source = format!(
        "const char marker[] = \"MARKER-1\";\nconst unsigned char fill[{MEMBER}] = {{1}};\n\
         const char *f(void) {{ return fill[0] ? marker : 0; }}\n"
    );
    compile(dir, triple, "member", &source, true);
    checked(command_in("llvm-ar", dir).args(["rcsD", "libm.a", "member.o"]));
    compile(dir, triple, "main", "const char *f(void);\nconst char *_start(void) { return f(); }\n", true);
}

/// Give `libm.a` the bytes of another version, which differ only in the
/// marker, without replacing the file.
fn rewrite(dir: &Path, version: usize) {
    let bytes = std::fs::read(dir.join("libm.a")).unwrap();
    let digit = bytes.windows(7).position(|bytes| bytes == b"MARKER-").unwrap() + 7;
    let file = File::options().write(true).open(dir.join("libm.a")).unwrap();
    file.write_all_at(format!("{version}").as_bytes(), digit as u64).unwrap();
}

fn marker(dir: &Path) -> Option<u8> {
    let image = read_output(dir.join("out")).unwrap();
    let at = image.windows(7).position(|bytes| bytes == b"MARKER-")?;
    Some(image[at + 7])
}

/// A link reports success before it has recorded its cache, so a build may
/// rewrite an archive meanwhile. Its members were hashed from the live
/// mapping: the cache paired an old output with new members, and every later
/// link kept that output.
#[test]
fn an_archive_rewritten_after_the_link_is_linked_again() {
    for (triple, linker) in [("x86_64-linux-gnu", "ld.lld"), ("wasm32", "wasm-ld")] {
        let dir = tempfile::tempdir().unwrap();
        let dir = dir.path();
        archive(dir, triple);
        let linker_path = bald_as(dir, linker);
        let link = |cache: &str| {
            let mut command = command_in(&linker_path, dir);
            command.args(["--incremental", "main.o", "libm.a", "-o", "out"]).env("BALD_CACHE", dir.join(cache));
            if linker == "wasm-ld" {
                command.args(["--entry=_start", "--export=f"]);
            }
            command
        };
        for round in 0..40 {
            let cache = format!("cache{round}");
            rewrite(dir, 1);
            let _ = std::fs::remove_file(dir.join("out"));
            let mut first = link(&cache).spawn().unwrap();
            // The output appears whole; its cache is recorded after that.
            while !dir.join("out").exists() && first.try_wait().unwrap().is_none() {}
            std::thread::sleep(Duration::from_micros(40 * (round % 10)));
            rewrite(dir, 2);
            assert!(first.wait().unwrap().success());
            checked(&mut link(&cache));
            assert_eq!(marker(dir), Some(b'2'), "{linker} {round}");
            // And back: no record may call the old members the new output's.
            rewrite(dir, 1);
            checked(&mut link(&cache));
            assert_eq!(marker(dir), Some(b'1'), "{linker} {round}, restored");
        }
    }
}

/// The relink proof looks at the output by name. One renamed over it before
/// the patch was then patched as if it were the cached image, or kept as the
/// cache's own.
#[test]
fn an_output_replaced_during_a_relink_is_not_patched() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let linker = bald_as(dir, "ld.lld");
    // `g` moves between the two layouts, so a patch meant for one tears the other.
    let unit = |name: &str, value: u8, room: usize| {
        let source = format!(
            ".text\n.skip {room}, 0x90\n.globl {name}\n{name}: mov ${value}, %eax\nret\n\
             .section .rodata.{name},\"a\"\n.ascii \"{name}-is-{value}.\"\n"
        );
        bald_test_support_incremental::x86_64_asm(dir, &format!("{name}{value}"), &source);
    };
    unit("g", 1, 64);
    unit("g", 2, 64);
    unit("g", 3, 9000);
    let start = ".globl _start\n_start: call g\nmov %eax, %edi\nmov $60, %eax\nsyscall\n";
    bald_test_support_incremental::x86_64_asm(dir, "start", start);
    let link = |out: &str, object: &str, cache: bool| {
        std::fs::copy(dir.join(object), dir.join("g.o")).unwrap();
        let mut command = command_in(&linker, dir);
        command.args(["start.o", "g.o", "-o", out]);
        if cache {
            command.arg("--incremental").env("BALD_CACHE", dir.join("cache"));
        } else {
            command.env("BALD_CACHE", "0");
        }
        command
    };
    let run = || Command::new(dir.join("out")).status().unwrap().code();
    checked(&mut link("other", "g3.o", false));
    for round in 0..60 {
        checked(&mut link("out", "g1.o", true));
        assert_eq!(run(), Some(1), "round {round}");
        std::fs::copy(dir.join("other"), dir.join("replacement")).unwrap();
        let mut relink = link("out", "g2.o", true).spawn().unwrap();
        std::thread::sleep(Duration::from_micros(200 * (round % 30)));
        std::fs::rename(dir.join("replacement"), dir.join("out")).unwrap();
        assert!(relink.wait().unwrap().success(), "round {round}");
        // Whichever came last is whole, and the next link restores its own.
        let raced = run();
        assert!(matches!(raced, Some(2 | 3)), "round {round}: {raced:?}");
        checked(&mut link("out", "g2.o", true));
        assert_eq!(run(), Some(2), "round {round}, after {raced:?}");
    }
}

/// Another link of the same output may write it between a link's publication
/// and the record of its cache, which then called that output its own: every
/// later link kept it. `--force-exe-suffix` copies the output there, and a
/// FIFO at the copy's name holds the link until the other one is done.
#[test]
fn an_output_another_link_wrote_is_not_recorded_as_this_one() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let linker = bald_as(dir, "ld.bfd");
    let start = ".globl _start\n_start: call g\nmov %eax, %edi\nmov $60, %eax\nsyscall\n";
    bald_test_support_incremental::x86_64_asm(dir, "start", start);
    for value in [1, 2] {
        let source = format!(".globl g\ng: mov ${value}, %eax\nret\n");
        bald_test_support_incremental::x86_64_asm(dir, &format!("g{value}"), &source);
    }
    let link = |object: &str, cache: &str| {
        let mut command = command_in(&linker, dir);
        command.args(["--incremental", "--force-exe-suffix", "start.o", object, "-o", "out"]);
        command.env("BALD_CACHE", dir.join(cache));
        command
    };
    let run = || Command::new(dir.join("out")).status().unwrap().code();
    checked(command_in("mkfifo", dir).arg("out.exe"));
    let mut held = link("g1.o", "cache1").spawn().unwrap();
    while !dir.join("out").exists() {
        assert!(held.try_wait().unwrap().is_none(), "the link failed");
        std::thread::sleep(Duration::from_millis(1));
    }
    // A link of its own directory, as its copy would wait for the FIFO too.
    let other = dir.join("other");
    std::fs::create_dir(&other).unwrap();
    checked(link("g2.o", "cache2").args(["-o", "other/out"]));
    std::fs::rename(other.join("out"), dir.join("out")).unwrap();
    let mut copy = Vec::new();
    std::io::Read::read_to_end(&mut File::open(dir.join("out.exe")).unwrap(), &mut copy).unwrap();
    assert!(held.wait().unwrap().success());
    assert_eq!(run(), Some(2));
    std::fs::remove_file(dir.join("out.exe")).unwrap();
    checked(&mut link("g1.o", "cache1"));
    assert_eq!(run(), Some(1));
}

/// A link of the same Wasm output that was stopped while it recorded its
/// cache keeps the cache's lock: the next link waited for it without end.
#[test]
fn a_stopped_wasm_recording_does_not_hang_the_next_link() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    archive(dir, "wasm32");
    let linker = bald_as(dir, "wasm-ld");
    let link = || {
        let mut command = command_in("timeout", dir);
        command.arg("60").arg(&linker).args(["--incremental", "main.o", "libm.a", "--export=f", "-o", "out"]);
        checked(command.env("BALD_INTERNAL_USER_CACHE", dir.join("user")).env_remove("BALD_CACHE"));
    };
    link();
    let find = command_in("find", dir).args([".", "-name", "*.lock"]).output().unwrap();
    let locks = String::from_utf8(find.stdout).unwrap();
    let lock = locks.lines().find(|path| path.contains("out")).expect("the link made its lock");
    let held = File::options().write(true).open(dir.join(lock)).unwrap();
    held.lock().unwrap();
    link();
    assert_eq!(marker(dir), Some(b'1'));
}
