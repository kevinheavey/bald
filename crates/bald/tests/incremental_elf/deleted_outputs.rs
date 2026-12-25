//! Builds that delete their output before each link, as Libtool and Automake
//! do, linked with the default settings.
#![cfg(target_os = "linux")]
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_drivers::command_in;
use std::os::unix::fs::{FileExt as _, PermissionsExt as _};
use std::path::PathBuf;
use std::process::Output;

/// A program whose exit status `value.s` holds, beside an object no edit touches.
struct Build {
    t: TestDir,
    user_cache: Option<PathBuf>,
    fork: &'static str,
}

impl Build {
    fn new() -> Option<Self> {
        let mut build = Self { t: TestDir::x86_64()?, user_cache: None, fork: "--no-fork" };
        // A smaller output gets no copy.
        build.t.compile("entry.s", &format!("{ENTRY}.section .rodata\n.fill 300000,4,0x1234567\n"), &["-g"]);
        build.edit(1);
        Some(build)
    }

    fn edit(&mut self, status: u8) {
        self.t.compile("value.s", &value(status), &["-g"]);
    }

    fn try_link(&self, program: &str, flags: &[&str]) -> (bool, String) {
        let mut command = command_in(program, self.t.dir.path());
        command.args(["--stats", "-o", "out", "entry.o", "value.o", self.fork]).args(flags);
        if let Some(cache) = &self.user_cache {
            command.env("BALD_INTERNAL_USER_CACHE", cache);
        }
        let Output { status, stderr, .. } = command
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .env_remove("COLLECT_GCC_OPTIONS")
            .output()
            .unwrap();
        (status.success(), String::from_utf8_lossy(&stderr).into_owned())
    }

    #[track_caller]
    fn link(&self, status: i32) -> String {
        self.link_with(&[], status)
    }

    #[track_caller]
    fn link_with(&self, flags: &[&str], status: i32) -> String {
        let (linked, log) = self.try_link(bald_executable().to_str().unwrap(), flags);
        assert!(linked, "{log}");
        assert_eq!(run(&self.t.path("out")).status.code(), Some(status), "{log}");
        log
    }

    fn delete(&self) {
        std::fs::remove_file(self.t.path("out")).unwrap();
    }

    fn entry(&self) -> PathBuf {
        match &self.user_cache {
            None => self.t.cache_dir("out"),
            Some(cache) => {
                let mut entries = std::fs::read_dir(cache.join("bald/links")).unwrap().flatten();
                entries.find(|entry| entry.file_name().to_string_lossy().ends_with("-out")).unwrap().path()
            }
        }
    }

    fn copy(&self) -> PathBuf {
        self.entry().join("out.bald-cache.output")
    }

    /// Two links, the second of which finds the output of the first deleted.
    #[track_caller]
    fn delete_once(&mut self) {
        self.link(1);
        self.edit(2);
        self.delete();
        let log = self.link(2);
        assert!(!patched(&log) && !log.contains("deferred"), "{log}");
        assert!(self.copy().is_file(), "no copy kept: {log}");
    }
}

const ENTRY: &str = ".text\n.globl _start\n_start: call value; mov %eax,%edi; mov $60,%eax; syscall\n";

fn value(status: u8) -> String {
    format!(".text\n.globl value\nvalue: mov ${status},%eax; ret\n")
}

fn patched(log: &str) -> bool {
    ["patch-link: ", "replace-link: "].iter().any(|kind| log.contains(kind))
}

#[test]
fn edits_patch_once_a_link_has_found_its_output_deleted() {
    let Some(mut build) = Build::new() else { return };
    build.delete_once();
    for status in 3..7 {
        build.edit(status);
        build.delete();
        let log = build.link(status.into());
        assert!(patched(&log), "edit {status}: {log}");
    }
    build.delete();
    let log = build.link(6);
    assert!(log.contains("null-link"), "{log}");
    build.edit(7);
    build.delete();
    assert!(patched(&build.link(7)), "the copy a null link restored serves the next link");
    // The build's directory holds nothing it did not ask for.
    let mut names: Vec<_> = std::fs::read_dir(build.t.dir.path())
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    assert_eq!(names, ["entry.o", "entry.s", "out", "value.o", "value.s"]);
}

#[test]
fn a_forked_link_keeps_a_copy_of_an_output_the_build_moves_at_once() {
    let Some(mut build) = Build::new() else { return };
    build.fork = "--fork";
    // The next link waits for no teardown of so small an output.
    let settle = || std::thread::sleep(std::time::Duration::from_millis(500));
    for status in 1..6 {
        build.edit(status);
        let log = build.link(status.into());
        std::fs::rename(build.t.path("out"), build.t.path("installed")).unwrap();
        settle();
        assert_eq!(patched(&log), status > 2, "{log}");
    }
}

#[test]
fn a_build_that_leaves_its_output_keeps_no_copy() {
    let Some(mut build) = Build::new() else { return };
    build.link(1);
    for status in 2..5 {
        build.edit(status);
        build.link(status.into());
    }
    assert!(!build.copy().exists());
    assert!(!build.entry().join("out.bald-cache.output-deleted").exists());
}

/// A full link of a small output is as fast as a patch of its copy.
#[test]
fn a_small_output_gets_no_copy_until_it_grows() {
    let Some(mut build) = Build::new() else { return };
    build.t.compile("entry.s", ENTRY, &["-g"]);
    build.link(1);
    for status in 2..5 {
        build.edit(status);
        build.delete();
        let log = build.link(status.into());
        assert!(log.contains("deferred") && !build.copy().exists(), "{log}");
    }
    build.t.compile("entry.s", &format!("{ENTRY}.section .rodata\n.fill 300000,4,0x1234567\n"), &["-g"]);
    for (status, copied) in [(5, false), (6, true), (7, true)] {
        build.edit(status);
        build.delete();
        let log = build.link(status.into());
        assert_eq!(build.copy().exists(), copied, "{log}");
        assert_eq!(patched(&log), status == 7, "{log}");
    }
}

#[test]
fn a_clean_rebuild_prepares_no_cache() {
    let Some(mut build) = Build::new() else { return };
    build.link(1);
    std::thread::sleep(std::time::Duration::from_millis(20));
    build.delete();
    build.t.compile("entry.s", ENTRY, &["-g"]);
    build.edit(2);
    let log = build.link(2);
    assert!(log.contains("deferred (its last output was moved or changed)"), "{log}");
    assert!(!build.copy().exists() && !build.entry().join("out.bald-cache").exists());
}

/// `make clean && make` after edits: the patched output, which is larger, does not come back.
#[test]
fn a_clean_rebuild_after_edits_starts_afresh() {
    let Some(mut build) = Build::new() else { return };
    let entry = std::fs::read_to_string(build.t.path("entry.s")).unwrap();
    build.delete_once();
    build.edit(3);
    build.delete();
    assert!(patched(&build.link(3)));
    let large = std::fs::metadata(build.t.path("out")).unwrap().len();
    for status in [3, 4] {
        std::thread::sleep(std::time::Duration::from_millis(20));
        build.delete();
        build.t.compile("entry.s", &entry, &["-g"]);
        build.edit(status);
        let log = build.link(status.into());
        assert!(log.contains("deferred (its last output was moved or changed)"), "{log}");
        assert!(!build.copy().exists());
        let out = std::fs::read(build.t.path("out")).unwrap();
        assert!((out.len() as u64) < large);
        build.link_with(&["--cache=0", "--no-incremental"], status.into());
        assert!(std::fs::read(build.t.path("out")).unwrap() == out, "not what a clean link writes");
    }
    // Edits then go on as after any first link.
    for status in 5..8 {
        build.edit(status);
        build.delete();
        assert_eq!(patched(&build.link(status.into())), status != 5);
    }
}

/// An optimized link leaves no room, so only edits that keep every size are
/// patched. Where none is, the copies stop, and are tried again later.
#[test]
fn copies_that_serve_no_link_are_given_up_for_a_while() {
    let Some(mut build) = Build::new() else { return };
    let mut grow = 0;
    let mut link = |build: &mut Build, status: u8, larger: bool| {
        grow += u32::from(larger);
        let padding = format!("{}.globl more\nmore: .fill {}\n", value(status), 64 * grow);
        build.t.compile("value.s", &padding, &["-g"]);
        build.delete();
        build.link_with(&["-O1"], status.into())
    };
    build.link_with(&["-O1"], 1);
    link(&mut build, 2, false);
    assert!(patched(&link(&mut build, 3, false)));
    for status in 4..7 {
        assert!(build.copy().is_file());
        let log = link(&mut build, status, true);
        assert!(!patched(&log) && !log.contains("deferred"), "{log}");
    }
    assert!(!build.copy().exists());
    for status in 7..11 {
        let log = link(&mut build, status, false);
        assert!(log.contains("deferred (its last output was moved or changed)"), "{log}");
        assert!(!build.copy().exists());
    }
    let log = link(&mut build, 11, false);
    assert!(!log.contains("deferred") && build.copy().is_file(), "{log}");
    assert!(patched(&link(&mut build, 12, false)));
}

/// Each change leaves a file that must not be restored; the link is full.
#[test]
fn a_copy_that_is_not_the_cached_output_is_not_restored() {
    type Damage = fn(&PathBuf);
    let damages: [(&str, Damage); 6] = [
        ("one byte, with its times put back", |copy| {
            let file = std::fs::File::options().read(true).write(true).open(copy).unwrap();
            let (time, len) = (file.metadata().unwrap().modified().unwrap(), file.metadata().unwrap().len());
            // The program's only `mov $2,%eax; ret`: a wrong restore would show as its exit status.
            let bytes = std::fs::read(copy).unwrap();
            let code = bytes.windows(6).position(|code| code == [0xb8, 2, 0, 0, 0, 0xc3]).unwrap();
            file.write_all_at(&[99], code as u64 + 1).unwrap();
            assert_eq!(file.metadata().unwrap().len(), len);
            file.set_modified(time).unwrap();
        }),
        ("cut short", |copy| std::fs::File::options().write(true).open(copy).unwrap().set_len(4096).unwrap()),
        ("lost its data in a crash", |copy| {
            let len = std::fs::metadata(copy).unwrap().len();
            std::fs::File::create(copy).unwrap().set_len(len).unwrap();
        }),
        ("gone", |copy| std::fs::remove_file(copy).unwrap()),
        ("a symbolic link", |copy| {
            let real = copy.with_extension("real");
            std::fs::rename(copy, &real).unwrap();
            std::os::unix::fs::symlink(real, copy).unwrap();
        }),
        ("a pipe", |copy| {
            std::fs::remove_file(copy).unwrap();
            assert!(std::process::Command::new("mkfifo").arg(copy).status().unwrap().success());
        }),
    ];
    for (what, damage) in damages {
        let Some(mut build) = Build::new() else { return };
        build.delete_once();
        damage(&build.copy());
        build.delete();
        // Nothing changed: were the copy believed, this would be a null link.
        let log = build.link(2);
        assert!(!log.contains("null-link") && !patched(&log), "{what}: {log}");
        build.edit(3);
        build.delete();
        assert!(patched(&build.link(3)), "{what}: a new copy serves again");
    }
}

/// `strip`, `chrpath` and an install step may write the output in place.
#[test]
fn a_change_to_the_output_is_not_restored() {
    let Some(mut build) = Build::new() else { return };
    build.delete_once();
    for status in 3..5 {
        let out = build.t.path("out");
        assert!(std::process::Command::new("strip").arg(&out).status().unwrap().success());
        std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o500)).unwrap();
        build.edit(status);
        build.delete();
        let log = build.link(status.into());
        assert!(patched(&log), "{log}");
        assert_eq!(std::fs::metadata(&out).unwrap().permissions().mode() & 0o500, 0o500);
        assert_ne!(std::fs::metadata(&out).unwrap().permissions().mode() & 0o777, 0o500);
        let symbols = std::process::Command::new("nm").arg(&out).output().unwrap().stdout;
        assert!(String::from_utf8_lossy(&symbols).contains(" T value"));
    }
}

#[test]
fn a_restored_output_has_the_mode_of_a_new_one() {
    let Some(mut build) = Build::new() else { return };
    // One umask for all links: a link under another is a full one.
    let program = build.t.path("masked");
    let script = format!("#!/bin/sh\numask 027\nexec '{}' \"$@\"\n", bald_executable().display());
    std::fs::write(&program, script).unwrap();
    std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
    assert!(build.try_link(program.to_str().unwrap(), &[]).0);
    for status in 2..5 {
        build.edit(status);
        build.delete();
        let (linked, log) = build.try_link(program.to_str().unwrap(), &[]);
        assert!(linked && patched(&log) == (status != 2), "{log}");
        assert_eq!(std::fs::metadata(build.t.path("out")).unwrap().permissions().mode() & 0o777, 0o750);
        let copy = std::fs::metadata(build.copy()).unwrap();
        assert_eq!(copy.permissions().mode() & 0o777, 0o600, "the copy is private");
    }
}

/// The output was gone when the link began: a link that fails leaves none,
/// as `ld.lld` too, which leaves an old output alone.
#[test]
fn a_failed_link_leaves_no_restored_output() {
    for name in ["ld.bfd", "ld.lld"] {
        let Some(mut build) = Build::new() else { return };
        let program = build.t.path(name);
        std::os::unix::fs::symlink(bald_executable(), &program).unwrap();
        let program = program.to_str().unwrap().to_owned();
        assert!(build.try_link(&program, &[]).0);
        for status in [2, 3] {
            build.edit(status);
            build.delete();
            assert!(build.try_link(&program, &[]).0);
        }
        assert!(build.copy().is_file());
        build.t.compile("value.s", ".text\n.globl value\nvalue: jmp missing\n", &["-g"]);
        build.delete();
        let (linked, log) = build.try_link(&program, &[]);
        assert!(!linked && log.contains("missing"), "{name}: {log}");
        assert!(!build.t.path("out").exists(), "{name}: a failed link left the last output");
    }
}

/// In containers the user's cache is on another file system than the build.
#[test]
fn the_cache_may_be_on_another_file_system() {
    use std::os::unix::fs::MetadataExt as _;
    let Some(mut build) = Build::new() else { return };
    let Ok(cache) = tempfile::tempdir_in("/dev/shm") else { return };
    let device = |path: &std::path::Path| std::fs::metadata(path).unwrap().dev();
    if device(cache.path()) == device(build.t.dir.path()) {
        return;
    }
    build.user_cache = Some(cache.path().to_owned());
    build.delete_once();
    for status in 3..5 {
        build.edit(status);
        build.delete();
        let log = build.link(status.into());
        assert!(patched(&log), "{log}");
    }
}
