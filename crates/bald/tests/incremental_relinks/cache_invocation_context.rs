#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use crate::support::success;
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_incremental::{checked, x86_64_object};
use std::io::Write as _;
use std::os::unix::fs::MetadataExt as _;
use std::path::Path;
use std::process::{Command, Output};

fn invoke(binary: &Path, cwd: &Path, output: &Path, cache: &Path, args: &[&str]) -> Output {
    let mut command = Command::new(binary);
    command.current_dir(cwd).args(["--no-fork", "--threads=1", "--stats"]).args(args).arg("-o").arg(output);
    command.env("BALD_CACHE", cache);
    // These tests run copies of the linker they have just written. Another
    // test thread's child holds such a copy open for writing from its fork
    // until its exec, and executing the copy meanwhile fails with ETXTBSY.
    let mut attempts = 0;
    loop {
        match command.output() {
            Err(error) if error.kind() == std::io::ErrorKind::ExecutableFileBusy && attempts < 50 => {
                attempts += 1;
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
            result => break result.unwrap(),
        }
    }
}

#[test]
fn changed_directory_rechecks_origin_dependencies() {
    let dir = &bald_test_support_drivers::scratch_dir();
    let a = dir.join("a");
    let b = dir.join("b");
    for path in [&a, &b] {
        std::fs::create_dir(path).unwrap();
    }
    let binary = bald_test_support_base::bald_bfd_executable();
    let assemble = |cwd: &Path, name, source: &str| {
        x86_64_object(cwd, name, source);
    };
    assemble(&a, "dep", ".text\n.globl dep\ndep: ret\n");
    assemble(&a, "root", ".text\n.globl root\nroot: jmp dep@PLT\n");
    assemble(&a, "entry", ".text\n.globl _start\n_start: call root@PLT\n");
    for (cwd, source) in [(&a, "dep"), (&b, "other")] {
        if source == "other" {
            assemble(cwd, "dep", ".text\n.globl other\nother: ret\n");
        }
        checked(
            command_in(&binary, cwd)
                .args(["--no-fork", "-shared", "-soname", "libdep.so", "dep.o", "-o", "libdep.so"])
                .env("BALD_CACHE", "0"),
        );
    }
    checked(
        command_in(&binary, &a)
            .args([
                "--no-fork",
                "-shared",
                "-soname",
                "libroot.so",
                "root.o",
                "--no-as-needed",
                "libdep.so",
                "-rpath",
                "$ORIGIN",
                "-o",
                "libroot.so",
            ])
            .env("BALD_CACHE", "0"),
    );
    for name in ["entry.o", "libroot.so"] {
        std::fs::copy(a.join(name), b.join(name)).unwrap();
    }
    let output = dir.join("out");
    let cache = dir.join("cache");
    let args = ["entry.o", "libroot.so"];
    success(invoke(&binary, &a, &output, &cache, &args));
    assert!(success(invoke(&binary, &a, &output, &cache, &args)).contains("null-link:"));
    // The old absolute dependency remains intact. Only the current directory
    // changes which libdep.so $ORIGIN should find.
    for cache in [&cache, Path::new("0")] {
        let result = invoke(&binary, &b, &output, cache, &args);
        assert!(!result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        assert!(String::from_utf8_lossy(&result.stderr).contains("undefined reference to `dep'"));
    }
}

/// The linker knows itself by its build ID where it has one: a hard link to
/// it (`perf` makes one of each program it records) or a copy of it, as a
/// restored build cache is, runs the same code and relinks from the cache.
#[test]
fn a_linked_or_copied_linker_keeps_its_cache() {
    let dir = &bald_test_support_drivers::scratch_dir();
    let binary = dir.join("bald");
    std::fs::copy(bald_executable(), &binary).unwrap();
    let has_id = Command::new("readelf").arg("-n").arg(&binary).output().unwrap();
    if !String::from_utf8_lossy(&has_id.stdout).contains("NT_GNU_BUILD_ID") {
        return;
    }
    x86_64_object(dir, "entry", ".text\n.globl _start\n_start: mov $60,%eax; syscall\n");
    let (output, cache) = (dir.join("out"), dir.join("cache"));
    success(invoke(&binary, dir, &output, &cache, &["entry.o"]));
    std::fs::hard_link(&binary, dir.join("linked")).unwrap();
    assert!(success(invoke(&binary, dir, &output, &cache, &["entry.o"])).contains("null-link:"));
    std::thread::sleep(std::time::Duration::from_millis(20));
    let copied = dir.join("copied");
    std::fs::copy(&binary, &copied).unwrap();
    assert!(success(invoke(&copied, dir, &output, &cache, &["entry.o"])).contains("null-link:"));
}

#[test]
fn in_place_linker_upgrade_cannot_reuse_its_old_output() {
    let dir = &bald_test_support_drivers::scratch_dir();
    let binary = dir.join("bald");
    std::fs::copy(bald_executable(), &binary).unwrap();
    x86_64_object(
        dir,
        "entry",
        ".text\n.globl _start,_entry\n\
        _start: mov $7,%edi; jmp exit\n_entry: mov $9,%edi\n\
        exit: mov $60,%eax; syscall\n",
    );
    let output = dir.join("out");
    let cache = dir.join("cache");
    let link = |cache: &Path| invoke(&binary, dir, &output, cache, &["entry.o"]);
    success(link(&cache));
    assert!(success(link(&cache)).contains("null-link:"));
    assert_eq!(Command::new(&output).status().unwrap().code(), Some(7));

    let metadata = std::fs::metadata(&binary).unwrap();
    let mut bytes = std::fs::read(&binary).unwrap();
    let view = bald_elf64_view::Elf64View::parse(&bytes).unwrap();
    let constants: Vec<_> = (0..view.section_count())
        .filter_map(|i| view.section(i))
        .filter(|&s| matches!(view.section_name(s), Some(b".text" | b".rodata")))
        .map(|s| s.file_range(bytes.len()).unwrap())
        .collect();
    // Simulate a same-size linker revision changing entry-point constants.
    // Patch constants only; preserve this executable's inode and mtime.
    let mut replaced = 0;
    // Optimizers may materialize the string with an immediate instruction.
    for range in constants {
        for at in range.start..range.end.saturating_sub(5) {
            // Preserve suffixes of other symbols such as __bss_start: changing
            // those too can make the simulated linker revision invalid itself.
            let embedded = at > range.start && (bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_');
            if !embedded && &bytes[at..at + 6] == b"_start" {
                bytes[at..at + 6].copy_from_slice(b"_entry");
                replaced += 1;
            }
        }
    }
    assert!(replaced > 0);
    // A revision is another build: where the linker knows itself by its
    // build ID, that differs too.
    let view = bald_elf64_view::Elf64View::parse(&bytes).unwrap();
    let noted = (0..view.section_count()).filter_map(|i| view.section(i));
    let noted = noted.filter(|&s| view.section_name(s) == Some(b".note.gnu.build-id".as_slice()));
    if let Some(id) = noted.filter_map(|s| s.file_range(bytes.len())).next_back() {
        bytes[id.end - 1] ^= 1;
    }
    let mut file = std::fs::OpenOptions::new().write(true).open(&binary).unwrap();
    file.write_all(&bytes).unwrap();
    file.set_times(std::fs::FileTimes::new().set_modified(metadata.modified().unwrap())).unwrap();
    drop(file);
    let upgraded = std::fs::metadata(&binary).unwrap();
    assert_eq!(upgraded.ino(), metadata.ino());
    assert_eq!(upgraded.len(), metadata.len());
    assert_eq!(upgraded.modified().unwrap(), metadata.modified().unwrap());
    let log = success(link(&cache));
    assert!(!log.contains("null-link:"), "{log}");
    let cached_exit = Command::new(&output).status().unwrap().code();
    let cached = bald_test_support_incremental::read_output(&output).unwrap();
    success(link(Path::new("0")));
    assert_eq!(cached_exit, Command::new(&output).status().unwrap().code());
    assert_eq!(cached, bald_test_support_incremental::read_output(&output).unwrap());
}

/// GNU ld looks for a `-T` script's `INPUT(a.o)` in the current directory and
/// then along `-L`: an `a.o` that later appears in an earlier directory is
/// the one a link reads. The relink did not look there and kept the stale
/// output.
#[test]
fn a_script_input_found_earlier_on_the_search_path_relinks() {
    let dir = &bald_test_support_drivers::scratch_dir();
    for sub in ["d1", "d2"] {
        std::fs::create_dir_all(dir.join(sub)).unwrap();
    }
    x86_64_object(dir, "m", ".text\n.globl _start\n_start: call foo\n mov %eax,%edi\n mov $60,%eax\n syscall\n");
    x86_64_object(dir, "old", ".text\n.globl foo\nfoo: mov $3,%eax\n ret\n");
    x86_64_object(dir, "new", ".text\n.globl foo\nfoo: mov $5,%eax\n ret\n");
    std::fs::rename(dir.join("old.o"), dir.join("d2/a.o")).unwrap();
    let script = "ENTRY(_start)\nINPUT(a.o)\nSECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text*) } }\n";
    std::fs::write(dir.join("s.ld"), script).unwrap();
    let (output, cache) = (dir.join("out"), dir.join("cache"));
    let link = || {
        let mut command = Command::new(bald_executable());
        command.current_dir(dir).args(["-flavor", "ld.bfd", "--no-fork", "--stats", "-L", "d1", "-L", "d2"]);
        success(command.args(["-T", "s.ld", "m.o", "-o"]).arg(&output).env("BALD_CACHE", &cache).output().unwrap())
    };
    let status = || Command::new(&output).status().unwrap().code();
    link();
    assert!(link().contains("null-link:"));
    assert_eq!(status(), Some(3));
    std::fs::rename(dir.join("new.o"), dir.join("d1/a.o")).unwrap();
    link();
    assert_eq!(status(), Some(5), "the relink kept d2/a.o");
}
