#![cfg(target_os = "linux")]
use std::path::Path;
use std::process::Command;

use bald_test_support_base::bald_bfd_executable;

const GNU_LD: &str = "/opt/bald-test/binutils-2.44/bin/ld";

/// `ld --help` as printed by the linker at `ld` (stdout and stderr, as
/// `$LD --help 2>&1` sees it).
fn help(ld: &Path) -> String {
    let out = Command::new(ld).arg("--help").env("BALD_CACHE", "0").output().expect("spawn ld --help");
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// GCC's probe: `$gcc_cv_ld --help 2>&1 | grep -- '--compress-debug-sections.*\<FORMAT\>'`.
fn lists_compress_format(help: &str, format: &str) -> bool {
    help.lines().any(|line| {
        line.find("--compress-debug-sections").is_some_and(|at| {
            line[at..].split(|c: char| !(c.is_ascii_alphanumeric() || c == '-' || c == '_')).any(|w| w == format)
        })
    })
}

/// Configure scripts decide linker features by grepping `$LD --help`. GCC's
/// configure sets HAVE_LD_COMPRESS_DEBUG from `grep --
/// '--compress-debug-sections.*\<zlib-gabi\>'` (and `\<zstd\>` for level 2);
/// libstdc++ adds `-Wl,-z,relro` only if `$LD -v --help | grep "z relro"`
/// matches. GNU ld 2.44 prints
/// `--compress-debug-sections=[none|zlib|zlib-gnu|zlib-gabi|zstd]` and one line
/// per `-z` keyword (`-z relro  Create RELRO program header`, ...). A GCC
/// configured with bald as its linker therefore gets HAVE_LD_COMPRESS_DEBUG=0,
/// whose LINK_COMPRESS_DEBUG_SPEC makes the built driver reject every `-gz`
/// with "-gz is not supported in this configuration" (the host gcc, configured
/// against GNU ld, emits `--compress-debug-sections=zstd` for `-gz=zstd`), and
/// libstdc++ is linked without its explicit `-z relro`.
#[test]
fn gnu_help_lists_compress_debug_formats_and_z_keywords() {
    let dir = tempfile_dir();
    let ld = dir.join("ld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &ld).unwrap();
    let bald = help(&ld);
    if Path::new(GNU_LD).exists() {
        let gnu = help(Path::new(GNU_LD));
        assert!(lists_compress_format(&gnu, "zlib-gabi") && lists_compress_format(&gnu, "zstd"), "{gnu}");
        assert!(gnu.contains("z relro"), "{gnu}");
    }
    let compress = bald.lines().filter(|l| l.contains("--compress-debug-sections")).collect::<Vec<_>>();
    assert!(
        lists_compress_format(&bald, "zlib-gabi") && lists_compress_format(&bald, "zstd"),
        "GCC's configure finds no compressed-debug support in bald's --help: {compress:?}"
    );
    assert!(bald.contains("z relro"), "libstdc++'s `grep \"z relro\"` finds no -z relro in bald's --help");
    std::fs::remove_dir_all(&dir).ok();
}

fn tempfile_dir() -> std::path::PathBuf {
    let dir =
        std::env::temp_dir().join(format!("bald-audit9-eco-{}-{:?}", std::process::id(), std::thread::current().id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// CMake reads the compiler's implicit library directories, and from them
/// `CMAKE_LIBRARY_ARCHITECTURE`, off the `clang -v` line whose program name
/// it takes for a linker's (`CMakeParseImplicitLinkInfo.cmake`): `ld`, or a
/// name that starts so. `find_library` misses Debian's multiarch directory
/// without it. The README has Clang run bald as `ld.bald` for this.
#[test]
fn cmake_reads_implicit_link_directories_past_the_name_the_readme_gives_clang() {
    let readme = include_str!("../../../../README.md");
    assert!(readme.contains("`--ld-path=/path/to/ld.bald`"), "the README names another link");
    if ["cmake", "clang"].iter().any(|tool| Command::new(tool).arg("--version").output().is_err()) {
        eprintln!("skipping: needs cmake and clang");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let ld = dir.path().join("ld.bald");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_bald"), &ld).unwrap();
    std::fs::write(
        dir.path().join("CMakeLists.txt"),
        "cmake_minimum_required(VERSION 3.10)\nproject(p C)\n\
         message(STATUS \"directories=${CMAKE_C_IMPLICIT_LINK_DIRECTORIES}\")\n",
    )
    .unwrap();
    let output = Command::new("cmake")
        .args(["-S", ".", "-B", "build", "-G", "Unix Makefiles", "-DCMAKE_C_COMPILER=clang"])
        .arg(format!("-DCMAKE_C_FLAGS=--ld-path={}", ld.display()))
        .current_dir(dir.path())
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{log}{}", String::from_utf8_lossy(&output.stderr));
    assert!(log.lines().any(|line| line.contains("directories=/")), "{log}");
}

fn assemble(dir: &Path, name: &str, text: &str) {
    std::fs::write(dir.join(format!("{name}.s")), text).unwrap();
    let status = Command::new("gcc").args(["-c", &format!("{name}.s")]).current_dir(dir).status().unwrap();
    assert!(status.success());
}

/// Builds extract the default script (`$LD -r --verbose`), edit it and pass
/// it back with `-r -T`. GNU ld prints a script for `-r` that keeps every
/// section apart; the final link's merged `.text.*` and dropped
/// `.note.GNU-stack`, which left the program an executable stack.
#[test]
fn the_default_script_of_a_relocatable_link_makes_an_object() {
    let dir = tempfile::tempdir().unwrap();
    let ld = dir.path().join("ld.bfd");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_bald"), &ld).unwrap();
    assemble(
        dir.path(),
        "a",
        ".section .text.f,\"ax\"\n.globl f\nf: ret\n.section .text.g,\"ax\"\n.globl g\ng: ret\n\
         .section .data.d,\"aw\"\n.long 1\n.section .note.GNU-stack,\"\"\n",
    );
    let output = Command::new(&ld).args(["-r", "--verbose"]).output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    let script = text.split("==================================================").nth(1).expect("a script");
    std::fs::write(dir.path().join("r.ld"), script).unwrap();
    let output = Command::new(&ld).args(["-r", "-T", "r.ld", "a.o", "-o", "r.o"]).current_dir(&dir).output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let sections = Command::new("readelf").args(["-SW", "r.o"]).current_dir(&dir).output().unwrap();
    let sections = String::from_utf8_lossy(&sections.stdout).into_owned();
    for name in [".text.f", ".text.g", ".data.d", ".note.GNU-stack"] {
        assert!(sections.split_whitespace().any(|word| word == name), "no {name}:\n{sections}");
    }
}

/// A container is often given one file of its host's as the output (`docker
/// run -v $PWD/app:/work/app`). No rename can replace a mounted file; GNU ld
/// and LLD write it.
#[cfg(target_os = "linux")]
#[test]
fn an_output_that_is_a_mount_point_is_written_in_place() {
    let dir = tempfile::tempdir().unwrap();
    assemble(dir.path(), "a", ".globl _start\n_start: ret\n");
    for name in ["host", "out", "host.map", "out.map", "host.d", "out.d"] {
        std::fs::write(dir.path().join(name), "old").unwrap();
    }
    let inside = "mount --bind host out && mount --bind host.map out.map && mount --bind host.d out.d || exit 77\n\
                  for i in 1 2 3; do \"$0\" --incremental -Map=out.map --dependency-file=out.d a.o -o out || exit 1; done";
    for name in ["ld.lld", "ld.bfd"] {
        let ld = dir.path().join(name);
        std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_bald"), &ld).unwrap();
        let output = Command::new("unshare")
            .args(["-r", "-m", "sh", "-c", inside])
            .arg(&ld)
            .env("BALD_CACHE", dir.path().join("cache"))
            .current_dir(&dir)
            .output()
            .unwrap();
        let errors = String::from_utf8_lossy(&output.stderr);
        if output.status.code() == Some(77) || errors.starts_with("unshare:") {
            eprintln!("skipping: no mount namespace here: {errors}");
            return;
        }
        assert!(output.status.success(), "{name}: {errors}");
        assert!(std::fs::read(dir.path().join("host")).unwrap().starts_with(b"\x7fELF"), "{name}");
        for report in ["host.map", "host.d"] {
            assert_ne!(std::fs::read(dir.path().join(report)).unwrap(), b"old", "{name} {report}");
        }
        let left: Vec<_> = (std::fs::read_dir(&dir).unwrap())
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .filter(|name| name.contains(".bald-") && !name.contains("cache"))
            .collect();
        assert!(left.is_empty(), "{left:?}");
        for file in ["host", "host.map", "host.d"] {
            std::fs::write(dir.path().join(file), "old").unwrap();
        }
    }
}

/// GNU ld writes an output it may write where it may not replace it: another
/// user's file in another user's directory. Only a file's owner may lease
/// it, so bald could not tell that no program had it mapped, and refused.
#[cfg(target_os = "linux")]
#[test]
fn another_users_writable_output_is_written_where_its_directory_is_not() {
    use std::os::unix::fs::PermissionsExt as _;
    use std::os::unix::process::CommandExt as _;
    if std::fs::metadata("/proc/self").map(|own| std::os::unix::fs::MetadataExt::uid(&own)).unwrap_or(1) != 0 {
        eprintln!("skipping: needs root to act as two users");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o755)).unwrap();
    assemble(dir.path(), "a", ".globl _start\n_start: ret\n");
    let ld = dir.path().join("ld.bfd");
    let bald = env!("CARGO_BIN_EXE_bald");
    std::fs::hard_link(bald, &ld).or_else(|_| std::fs::copy(bald, &ld).map(drop)).unwrap();
    let out = dir.path().join("out");
    std::fs::write(&out, "old").unwrap();
    std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o666)).unwrap();
    let mut link = Command::new(&ld);
    link.args(["a.o", "-o", "out"]).env("BALD_CACHE", "0").current_dir(&dir).uid(65534).gid(65534);
    let output = bald_test_support_base::elf_core::output_of(&mut link).unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    assert!(std::fs::read(&out).unwrap().starts_with(b"\x7fELF"));
}

/// LLD's names let an output be one of the inputs, whose bytes are still
/// mapped when the output opens. Truncating that file would lose them.
#[cfg(target_os = "linux")]
#[test]
fn an_input_that_cannot_be_replaced_is_not_truncated() {
    use std::os::unix::fs::PermissionsExt as _;
    use std::os::unix::process::CommandExt as _;
    if std::fs::metadata("/proc/self").map(|own| std::os::unix::fs::MetadataExt::uid(&own)).unwrap_or(1) != 0 {
        eprintln!("skipping: needs root to act as two users");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o755)).unwrap();
    assemble(dir.path(), "a", ".globl _start\n_start: ret\n.data\n.fill 1048576, 1, 0x5a\n");
    let ld = dir.path().join("ld.lld");
    let bald = env!("CARGO_BIN_EXE_bald");
    std::fs::hard_link(bald, &ld).or_else(|_| std::fs::copy(bald, &ld).map(drop)).unwrap();
    let input = dir.path().join("a.o");
    std::fs::set_permissions(&input, std::fs::Permissions::from_mode(0o666)).unwrap();
    let before = std::fs::read(&input).unwrap();
    let mut link = Command::new(&ld);
    link.args(["-r", "a.o", "-o", "a.o"]).env("BALD_CACHE", "0").current_dir(&dir).uid(65534).gid(65534);
    let output = bald_test_support_base::elf_core::output_of(&mut link).unwrap();
    assert!(std::fs::read(&input).unwrap() == before, "the input changed: {output:?}");
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && errors.contains("cannot replace output file"), "{output:?}");
}

/// The same through a mount, which the file's owner cannot replace either.
#[cfg(target_os = "linux")]
#[test]
fn a_mounted_input_is_not_truncated() {
    let dir = tempfile::tempdir().unwrap();
    let source = ".globl _start\n_start: ret\n.data\n.globl d\nd: .fill 1048576, 1, 0x5a\n\
                  .section .drectve,\"yn\"\n.ascii \" /include:d\"\n";
    std::fs::write(dir.path().join("a.s"), source).unwrap();
    let mut clang = Command::new("clang");
    clang.args(["-target", "x86_64-windows-msvc", "-c", "a.s", "-o", "host.obj"]).current_dir(&dir);
    if !clang.status().is_ok_and(|status| status.success()) {
        eprintln!("skipping: clang cannot assemble for Windows");
        return;
    }
    let link = dir.path().join("lld-link");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_bald"), &link).unwrap();
    std::fs::write(dir.path().join("a.obj"), "").unwrap();
    let host = dir.path().join("host.obj");
    let before = std::fs::read(&host).unwrap();
    let inside = "mount --bind host.obj a.obj || exit 77\n\
                  exec \"$0\" /entry:_start /subsystem:console /nodefaultlib a.obj /out:a.obj";
    let output = Command::new("unshare")
        .args(["-r", "-m", "sh", "-c", inside])
        .arg(&link)
        .env("BALD_CACHE", "0")
        .current_dir(&dir)
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    if output.status.code() == Some(77) || errors.starts_with("unshare:") {
        eprintln!("skipping: no mount namespace here: {errors}");
        return;
    }
    assert!(std::fs::read(&host).unwrap() == before, "the input changed: {output:?}");
    assert!(!output.status.success() && errors.contains("cannot replace output file"), "{output:?}");
}

/// Package builds point HOME at a directory that must not exist
/// (`/nonexistent`, `/homeless-shelter`), often as root, who can make it.
/// Glib's tests then find a directory where they run a missing program.
#[test]
fn a_missing_home_is_not_made_for_the_default_cache() {
    let dir = tempfile::tempdir().unwrap();
    assemble(dir.path(), "a", ".globl _start\n_start: ret\n");
    let home = dir.path().join("nonexistent");
    let link = || {
        let output = Command::new(env!("CARGO_BIN_EXE_bald"))
            .args(["--incremental", "a.o", "-o", "a"])
            .env("HOME", &home)
            .envs([("BALD_INTERNAL_USER_CACHE", ""), ("XDG_CACHE_HOME", "")])
            .env_remove("BALD_CACHE")
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    };
    (0..3).for_each(|_| link());
    // The cache may be written after the link has returned.
    std::thread::sleep(std::time::Duration::from_millis(300));
    assert!(!home.exists());
    // One that is there holds it.
    std::fs::create_dir(&home).unwrap();
    link();
    let links = home.join(".cache/bald/links");
    assert!((0..100).any(|_| {
        std::thread::sleep(std::time::Duration::from_millis(50));
        links.is_dir()
    }));
}

/// Meson's `has_link_argument` and CMake's `check_linker_flag` ask whether the
/// linker has an option by linking with it. Under its own name Bald reads
/// every format's options, but no ELF linker has these.
#[test]
fn an_elf_link_refuses_the_options_only_other_formats_have() {
    let dir = tempfile_dir();
    assemble(&dir, "a", ".globl _start\n_start: ret\n");
    let object = dir.join("a.o");
    let link = |options: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_bald"));
        command.env("BALD_CACHE", "0").args(options).arg(&object).arg("-o").arg(dir.join("out"));
        command.output().unwrap()
    };
    for option in
        ["-dead_strip", "-search_paths_first", "-bind_at_load", "-no_compact_unwind", "--subsystem=windows", "/OPT:REF"]
    {
        for options in [["-m", "elf_x86_64", option], [option, "-m", "elf_x86_64"]] {
            let out = link(&options);
            let errors = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success() && errors.contains(option), "{options:?}: {errors}");
        }
    }
    for option in ["--gc-sections", "-dynamic-linker=/x", "-export-dynamic", "--spare-program-headers=3", "--no-fork"] {
        let out = link(&["-m", "elf_x86_64", option]);
        assert!(out.status.success(), "{option}: {}", String::from_utf8_lossy(&out.stderr));
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// libtool's `libtool.m4` gives up shared libraries when `$LD --help 2>&1 |
/// grep ': supported targets:.* elf'` fails, for an `LD` it does not know as
/// GNU ld by other means. `bald` run by its own name failed it.
#[test]
fn help_under_every_elf_name_passes_libtools_supported_targets_probe() {
    let dir = tempfile_dir();
    for name in ["bald", "ld", "ld.lld"] {
        let help = help(&bald_test_support_base::bald_as(&dir, name));
        let probed = help
            .lines()
            .any(|line| line.split_once(": supported targets:").is_some_and(|(_, targets)| targets.contains(" elf")));
        assert!(probed, "{name}: {help}");
        assert!(help.contains("no-whole-archive"), "{name}: {help}");
    }
}
