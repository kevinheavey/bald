#![cfg(target_os = "linux")]
use crate::support::assemble;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir};
use std::path::Path;
use std::process::{Command, Output};

/// `_start` calls `foo`; `foo.o` defines it; `baz.o` defines `baz`.
fn objects(dir: &Path) {
    assemble(dir, "start", ".globl _start\n_start: call foo\n mov %eax, %edi\n mov $60, %eax\n syscall");
    assemble(dir, "foo", ".globl foo\n.type foo,@function\nfoo: mov $1, %eax\n ret");
    assemble(dir, "baz", ".globl baz\n.type baz,@function\nbaz: mov $7, %eax\n ret");
}

fn ar(dir: &Path, args: &[&str]) {
    Command::new("ar").current_dir(dir).args(args).checked_output();
}

fn link(dir: &Path, personality: &str, args: &[&str]) -> Output {
    Command::new(bald_as(dir, personality)).current_dir(dir).env("BALD_CACHE", "0").args(args).output().unwrap()
}

/// GNU ld 2.42 and 2.44 (`elf_link_add_archive_symbols`)
/// refuse an archive that has members but no archive symbol table: "error
/// adding symbols: archive has no index; run ranlib to add one" (an empty
/// archive is accepted). GNU also extracts by that index, so a stale index
/// naming the wrong member leaves the symbol undefined; bald reads member
/// symbols instead. ld.lld 23 ignores the index and links (bald's ld.lld
/// personality matches).
#[test]
fn a34_libsearch_02_gnu_refuses_an_archive_without_an_index() {
    let dir = scratch_dir();
    objects(&dir);
    ar(&dir, &["rcS", "libfoo.a", "foo.o"]);
    let out = link(&dir, "ld", &["start.o", "libfoo.a", "-o", "out"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "GNU ld refuses an archive without an index; bald linked");
    assert!(stderr.contains("archive has no index"), "{stderr}");
}

/// GNU ld (`bfd_slurp_armap`) also accepts an a.out-era BSD index, whose name
/// stands in the member header rather than after a `#1/12` one.
#[test]
fn gnu_mode_accepts_a_bsd_index_named_in_its_header() {
    let dir = scratch_dir();
    objects(&dir);
    let foo = std::fs::read(dir.join("foo.o")).unwrap();
    let header = |name: &str, size| format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}`\n", 0, 0, 0, 644);
    // One entry: the name at 0 of the strings, the member after 24 bytes of index.
    let words = [8u32, 0, 8 + 60 + 24, 8].map(u32::to_le_bytes).concat();
    let index = [&words[..], &b"foo\0\0\0\0\0"[..]].concat();
    let archive = [
        &b"!<arch>\n"[..],
        header("__.SYMDEF", index.len()).as_bytes(),
        &index,
        header("foo.o/", foo.len()).as_bytes(),
        &foo,
    ]
    .concat();
    std::fs::write(dir.join("libfoo.a"), archive).unwrap();
    for args in [&["libfoo.a"][..], &["--whole-archive", "libfoo.a"]] {
        let out = link(&dir, "ld", &[&["start.o", "-o", "out"][..], args].concat());
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(1), "{args:?}");
    }
}

/// `-nostdlib` makes both GNU ld ("Only search library
/// directories explicitly specified on the command line. Library directories
/// specified in linker scripts (including linker scripts specified on the
/// command line) are ignored"; `ldfile_add_library_path` drops non-cmdline
/// dirs under `only_cmd_line_lib_dirs`) and ld.lld 23 (`readSearchDir` skips
/// the push when `ctx.arg.nostdlib`) ignore `SEARCH_DIR`, from `-T` scripts and
/// from positional scripts. GNU ld 2.42/2.44: "cannot find -lfoo"; ld.lld 23:
/// "unable to find library -lfoo".
#[test]
fn a34_libsearch_03_nostdlib_ignores_script_search_dirs() {
    let dir = scratch_dir();
    objects(&dir);
    std::fs::create_dir_all(dir.join("d")).unwrap();
    ar(&dir, &["rcs", "d/libfoo.a", "foo.o"]);
    std::fs::write(dir.join("sd.ld"), "SEARCH_DIR(d)\n").unwrap();
    std::fs::write(dir.join("full.ld"), "SEARCH_DIR(d)\nSECTIONS { .text : { *(.text) } }\n").unwrap();
    for personality in ["ld", "ld.lld"] {
        for args in [
            &["-nostdlib", "start.o", "sd.ld", "-lfoo", "-o", "out"][..],
            &["-nostdlib", "start.o", "-T", "full.ld", "-lfoo", "-o", "out"][..],
        ] {
            let out = link(&dir, personality, args);
            assert!(
                !out.status.success(),
                "{personality} {args:?}: -nostdlib must ignore the script's SEARCH_DIR, but bald found d/libfoo.a"
            );
        }
    }
}

/// GNU ld 2.42/2.44 open thin-archive members only when the
/// archive index makes them needed, so a thin archive whose unneeded member
/// file was deleted links; only a needed missing member is an error
/// ("error opening thin archive member"). ld.lld 23 opens every member up
/// front and errors (bald's ld.lld personality matches).
#[test]
fn a34_libsearch_05_gnu_thin_archive_tolerates_a_missing_unneeded_member() {
    let dir = scratch_dir();
    objects(&dir);
    ar(&dir, &["rcsT", "libm.a", "foo.o", "baz.o"]);
    std::fs::remove_file(dir.join("baz.o")).unwrap();
    let out = link(&dir, "ld", &["start.o", "libm.a", "-o", "out"]);
    assert!(out.status.success(), "GNU ld links; bald: {}", String::from_utf8_lossy(&out.stderr));
}

/// Ld.lld 23 `LinkerDriver::addFile` (archive case, lazy members) warns
/// "<archive>: archive member '<name>' is neither ET_REL nor LLVM bitcode" for
/// every member that is not a relocatable ELF object or bitcode: text files,
/// zero-length members, nested archives.
#[test]
fn a34_libsearch_06_lld_warns_for_non_object_archive_members() {
    let dir = scratch_dir();
    objects(&dir);
    std::fs::write(dir.join("junk.txt"), "hello text\n").unwrap();
    std::fs::write(dir.join("zero.o"), "").unwrap();
    ar(&dir, &["rcs", "libj.a", "junk.txt", "zero.o", "foo.o"]);
    let out = link(&dir, "ld.lld", &["start.o", "libj.a", "-o", "out"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    for member in ["junk.txt", "zero.o"] {
        assert!(
            stderr.lines().any(|line| line.contains(member) && line.contains("is neither ET_REL nor LLVM bitcode")),
            "LLD 23 warns for {member}; bald: {stderr}"
        );
    }
    let out = link(&dir, "ld.lld", &["--fatal-warnings", "start.o", "libj.a", "-o", "out"]);
    assert!(!out.status.success(), "LLD 23 fails under --fatal-warnings");
}

#[test]
fn repeated_archives_trace_only_the_opening_that_supplies_a_member() {
    let dir = scratch_dir();
    objects(&dir);
    assemble(&dir, "large", ".globl foo\nfoo: ret\n.data\n.space 131072");
    ar(&dir, &["rcs", "libj.a", "large.o"]);
    for threads in ["--threads=1", "--threads=4"] {
        let out = link(&dir, "ld.lld", &[threads, "--trace", "start.o", "libj.a", "libj.a", "-o", "out"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let trace = String::from_utf8_lossy(&out.stdout);
        assert_eq!(trace.matches("libj.a(large.o)").count(), 1, "{trace}");
    }
}

#[test]
fn repeated_archives_diagnose_foreign_members_on_every_visit() {
    let dir = scratch_dir();
    objects(&dir);
    std::fs::write(dir.join("notice"), vec![b'x'; 128 << 10]).unwrap();
    ar(&dir, &["rcs", "libj.a", "foo.o", "notice"]);
    for threads in ["--threads=1", "--threads=4"] {
        let out = link(&dir, "ld.lld", &[threads, "start.o", "libj.a", "libj.a", "libj.a", "-o", "out"]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{stderr}");
        assert_eq!(stderr.matches("archive member 'notice' is neither ET_REL nor LLVM bitcode").count(), 3, "{stderr}");
    }
}

/// Ld.lld 23 reports "archive member 'x' is neither ET_REL nor LLVM bitcode"
/// through `Warn(ctx)`, so `--fatal-warnings` turns it into an error and the
/// link fails.
#[test]
fn a34_libsearch_07_lld_fatal_warnings_covers_non_relocatable_archive_member() {
    let dir = scratch_dir();
    objects(&dir);
    let out = link(&dir, "ld.lld", &["-e", "baz", "baz.o", "-o", "exe.o"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    ar(&dir, &["rcs", "libexe.a", "exe.o"]);
    let out = link(&dir, "ld.lld", &["start.o", "foo.o", "libexe.a", "-o", "out"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success() && stderr.contains("is neither ET_REL nor LLVM bitcode"), "{stderr}");
    let out = link(&dir, "ld.lld", &["--fatal-warnings", "start.o", "foo.o", "libexe.a", "-o", "out"]);
    assert!(
        !out.status.success(),
        "LLD 23 fails under --fatal-warnings; bald: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}
