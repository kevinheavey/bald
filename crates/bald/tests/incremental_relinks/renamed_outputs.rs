// Builds that link to `<name>.tmp` and rename it to `<name>` (`-o $@.tmp &&
// mv $@.tmp $@`): the next link patches the renamed file, copied or moved back
// (see bald_output_renamed).
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::elf_core::default_cache_dir;
use bald_test_support_incremental::x86_64_asm;
use std::path::Path;
use std::process::Command;

fn command(dir: &Path, objects: &[&str]) -> Command {
    let mut command = Command::new(bald_test_support_base::bald_executable());
    command
        .current_dir(dir)
        .args(["--no-fork", "--stats", "-e", "entry", "-o", "app.tmp"])
        .args(objects)
        .env_remove("BALD_CACHE")
        .env_remove("BALD_INCREMENTAL")
        .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
        .env("DEBUGINFOD_URLS", "");
    command
}
fn link(dir: &Path, objects: &[&str]) -> String {
    let result = command(dir, objects).output().unwrap();
    let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
    assert!(result.status.success(), "{stderr}");
    stderr
}
fn rename(dir: &Path) {
    std::fs::rename(dir.join("app.tmp"), dir.join("app")).unwrap();
}
fn status(path: &Path) -> Option<i32> {
    bald_test_support_base::elf_core::output_of(&mut Command::new(path)).unwrap().status.code()
}
fn value(dir: &Path, name: &str, value: u8) {
    x86_64_asm(
        dir,
        name,
        &format!(".text\n.globl {name}\n{name}: mov ${value},%eax; ret\n.section .note.GNU-stack,\"\",@progbits\n"),
    );
}
fn sources(dir: &Path) {
    x86_64_asm(
        dir,
        "entry",
        ".text\n.globl entry\nentry: call v; mov %eax,%ebx; call w; lea (%rbx,%rax),%edi; mov $60,%eax; syscall\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    value(dir, "v", 11);
    value(dir, "w", 22);
}

/// The output a renamed build's next link starts from is the file the cache
/// recorded, not merely one of its size and time on the same inode. A file
/// rewritten in place after the link, its time put back, is linked afresh:
/// the next output holds what the inputs say, as a fresh link of them does.
#[test]
fn a_renamed_output_rewritten_in_place_with_its_time_restored_is_not_patched() {
    let dir = &bald_test_support_drivers::scratch_dir();
    sources(dir);
    x86_64_asm(dir, "pad", ".data\n.globl pad\npad: .zero 65536\n.section .note.GNU-stack,\"\",@progbits\n");
    let objects = ["entry.o", "v.o", "w.o", "pad.o"];
    for _ in 0..3 {
        link(dir, &objects);
        rename(dir);
    }
    assert!(default_cache_dir(&dir.join("app.tmp")).join("app.tmp.bald-cache").exists());
    assert_eq!(status(&dir.join("app")), Some(33));
    // Rewrite w's `mov $22,%eax` in place, the same size, and restore the time.
    let path = dir.join("app");
    let mut data = std::fs::read(&path).unwrap();
    let at = data.windows(5).position(|w| w == [0xb8, 22, 0, 0, 0]).unwrap();
    data[at + 1] = 23;
    let old = std::fs::metadata(&path).unwrap().modified().unwrap();
    {
        use std::io::{Seek, SeekFrom, Write};
        let mut file = std::fs::File::options().write(true).open(&path).unwrap();
        file.seek(SeekFrom::Start(at as u64 + 1)).unwrap();
        file.write_all(&[23]).unwrap();
        file.set_modified(old).unwrap();
    }
    assert_eq!(std::fs::read(&path).unwrap(), data);
    assert_eq!(status(&path), Some(34));
    value(dir, "v", 44);
    let log = link(dir, &objects);
    rename(dir);
    assert_eq!(status(&dir.join("app")), Some(66), "{log}");
}

/// A link in full makes `app.tmp` anew, whatever mode the build has given
/// `app`: so does one that starts from `app`, copied back or moved back.
#[test]
fn a_renamed_output_gets_the_mode_of_a_new_one() {
    use std::os::unix::fs::PermissionsExt as _;
    let mode = |path: &Path| std::fs::metadata(path).unwrap().permissions().mode() & 0o7777;
    for (size, relocatable) in [(16, false), (8 << 20, false), (16, true)] {
        let dir = &bald_test_support_drivers::scratch_dir();
        sources(dir);
        x86_64_asm(
            dir,
            "pad",
            &format!(".data\n.globl pad\npad: .zero {size}\n.section .note.GNU-stack,\"\",@progbits\n"),
        );
        let objects = ["entry.o", "v.o", "w.o", "pad.o", "-r"];
        let objects = &objects[..if relocatable { 5 } else { 4 }];
        link(dir, objects);
        let new = mode(&dir.join("app.tmp"));
        rename(dir);
        link(dir, objects);
        rename(dir);
        for (chosen, edited) in [(0o444, false), (0o444, true), (0o640, false), (0o700, true)] {
            std::fs::set_permissions(dir.join("app"), std::fs::Permissions::from_mode(chosen)).unwrap();
            if edited && !relocatable {
                value(dir, "v", if chosen == 0o444 { 12 } else { 13 });
            }
            let log = link(dir, objects);
            assert_eq!(log.contains("null-link:"), !edited || relocatable, "{log}");
            assert!(relocatable || log.contains("-link:"), "{log}");
            assert_eq!(mode(&dir.join("app.tmp")), new, "{size} {chosen:o} {log}");
            rename(dir);
        }
        if relocatable {
            continue;
        }
        // One that fails leaves the build's file its mode.
        std::fs::set_permissions(dir.join("app"), std::fs::Permissions::from_mode(0o500)).unwrap();
        x86_64_asm(dir, "w", ".text\n.globl w\nw: jmp missing\n.section .note.GNU-stack,\"\",@progbits\n");
        assert!(!command(dir, objects).output().unwrap().status.success());
        assert_eq!(mode(&dir.join("app")), 0o500);
    }
}

#[track_caller]
fn interrupted_relink(trace_args: &[&str], expected_rename: &str) {
    if !Command::new("strace").arg("-V").output().is_ok_and(|o| o.status.success()) {
        return;
    }
    let dir = &bald_test_support_drivers::scratch_dir();
    sources(dir);
    x86_64_asm(dir, "big", ".data\n.globl big\nbig: .zero 8388608\n.section .note.GNU-stack,\"\",@progbits\n");
    let objects = ["entry.o", "v.o", "w.o", "big.o"];
    for _ in 0..2 {
        link(dir, &objects);
        rename(dir);
    }
    assert!(default_cache_dir(&dir.join("app.tmp")).join("app.tmp.bald-cache").exists());
    let before = std::fs::read(dir.join("app")).unwrap();
    std::fs::set_permissions(dir.join("app"), std::os::unix::fs::PermissionsExt::from_mode(0o710)).unwrap();
    value(dir, "v", 44);
    let link = command(dir, &objects);
    let traced = Command::new("strace")
        .current_dir(dir)
        .args(["-f", "-o", "trace.log"])
        .args(trace_args)
        .arg(link.get_program())
        .args(link.get_args())
        .env_remove("BALD_CACHE")
        .env_remove("BALD_INCREMENTAL")
        .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
        .env("DEBUGINFOD_URLS", "")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&traced.stderr);
    if stderr.contains("strace: ") && stderr.contains("Operation not permitted") {
        return; // No ptrace here: nothing can interrupt the link deterministically.
    }
    let trace = std::fs::read_to_string(dir.join("trace.log")).unwrap();
    assert!(trace.contains(expected_rename), "{trace}\n{stderr}");
    assert!(trace.contains("SIGINT"), "{trace}\n{stderr}");
    assert!(!traced.status.success(), "{trace}\n{stderr}");
    assert!(dir.join("app").exists(), "the interrupted link left no `app`:\n{trace}\n{stderr}");
    assert_eq!(std::fs::read(dir.join("app")).unwrap(), before);
    let mode = std::os::unix::fs::PermissionsExt::mode(&std::fs::metadata(dir.join("app")).unwrap().permissions());
    assert_eq!(mode & 0o7777, 0o710);
}

/// A link interrupted by SIGINT or SIGTERM leaves the build's files as they
/// were. When a renamed build's output is too large to copy and the link
/// moves it back to `<name>.tmp` to patch it, an interrupt puts it back at
/// `<name>`: the command line never named that file.
#[test]
fn an_interrupted_relink_puts_back_the_renamed_output_it_moved() {
    // Deliver SIGINT as the link's first rename returns: that rename is the
    // one moving `app` back to `app.tmp`.
    interrupted_relink(
        &["-e", "trace=renameat2", "-e", "inject=renameat2:signal=SIGINT:when=1"],
        "\"app\", AT_FDCWD, \"app.tmp\"",
    );
}

/// The patch then stages the moved-back `<name>.tmp` under a working name
/// of its own before it writes. An interrupt that arrives once that file is
/// staged, before any patch write, still puts the previous output back at
/// `<name>`, its bytes unchanged.
#[test]
fn an_interrupted_relink_puts_back_the_renamed_output_it_staged() {
    // Deliver SIGINT as the first `rename` of `app.tmp` returns: the one
    // staging the moved-back output under the patch's working name.
    interrupted_relink(
        &["-P", "app.tmp", "-e", "trace=rename", "-e", "inject=rename:signal=SIGINT:when=1"],
        "rename(\"app.tmp\", \".app.tmp.bald-",
    );
}

/// Valid copies and moves still use the fast path, and the digest recorded
/// after a patch is the one needed to prove the following edit.
#[test]
fn renamed_outputs_patch_again_after_each_edit() {
    for bytes in [65536, 8388608] {
        let dir = &bald_test_support_drivers::scratch_dir();
        sources(dir);
        x86_64_asm(
            dir,
            "pad",
            &format!(".data\n.globl pad\npad: .zero {bytes}\n.section .note.GNU-stack,\"\",@progbits\n"),
        );
        let objects = ["entry.o", "v.o", "w.o", "pad.o"];
        for _ in 0..3 {
            link(dir, &objects);
            rename(dir);
        }
        for next in [44, 55] {
            value(dir, "v", next);
            let log = link(dir, &objects);
            assert!(log.contains("patch-link:"), "pad={bytes}: {log}");
            rename(dir);
            assert_eq!(status(&dir.join("app")), Some(i32::from(next) + 22), "{log}");
        }
    }
}
