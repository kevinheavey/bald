//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use bald_relink_cost::History;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::command_in;
#[cfg(target_os = "linux")]
use bald_test_support_lld::{Flavor, reference_lld_path};
#[cfg(target_os = "linux")]
use bald_test_support_macho::macho::{Md, assert_success, have_tools};
#[cfg(target_os = "linux")]
use bald_test_support_macho::tbd::{Tbd, stub_sdk};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::Output;

/// Use the same runtime-selected linker for direct commands and fixture helpers.
pub(crate) fn bald_in(dir: &Path) -> Command {
    command_in(bald_test_support_base::bald_executable(), dir)
}

pub(crate) fn relink_command(dir: &Path, cold: bool) -> Command {
    let mut command = bald_in(dir);
    command.env("BALD_CACHE", if cold { "0" } else { "cache" });
    command
}

pub(crate) fn relink_mode(dir: &Path, cold: bool, incremental: bool) -> Command {
    let mut command = relink_command(dir, cold);
    if incremental {
        command.arg("--incremental");
    }
    command
}

pub(crate) fn entry_command(dir: &Path, cold: bool) -> Command {
    let mut command = relink_command(dir, cold);
    command.args(bald_test_support_incremental::SERIAL_STATS).args(["--build-id=none", "-e", "entry", "entry.o"]);
    command
}

/// Finish an ELF link with a separate entry object. Some tests overwrite
/// the cached image on the cold link, others keep it for a byte comparison.
pub(crate) fn link_entry(command: &mut Command, inputs: &[impl AsRef<std::ffi::OsStr>], output: &str) -> String {
    bald_test_support_incremental::checked(command.args(["-e", "entry", "entry.o"]).args(inputs).args(["-o", output]))
}

pub(crate) fn link_entry_for_comparison(command: &mut Command, cold: bool, inputs: &[&str]) -> String {
    link_entry(command.arg("--build-id=none"), inputs, if cold { "fresh" } else { "out" })
}

pub(crate) fn bald_bin(dir: &Path) -> PathBuf {
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    bald_as(&bin, "ld");
    bin
}

/// Runs `program` in `dir` with `args` and relink cache `cache`; returns
/// stderr.
#[cfg(target_os = "linux")]
pub(crate) fn checked(dir: &Path, program: &str, cache: &str, args: &[&str]) -> String {
    let output = Command::new(program).current_dir(dir).env("BALD_CACHE", cache).args(args).output().unwrap();
    assert!(output.status.success(), "{program} {args:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn command_stderr(command: &mut Command) -> String {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// Links `objects` with `driver` and `link` under a cache with
/// `--incremental`, writes `edit` and recompiles it with `compile`,
/// relinks under the cache (`out`) and links fresh (`fresh`). Returns the
/// relink's stats.
#[cfg(target_os = "linux")]
pub(crate) fn edit_and_relink(
    dir: &Path,
    driver: impl Fn(&str, &[&str]) -> String,
    compile: &[&str],
    edit: (&str, &str),
    objects: &[&str],
    link: &[&str],
) -> String {
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let link_to = |out: &str, cache: &str, extra: &[&str]| {
        let mut args: Vec<&str> = objects.to_vec();
        args.extend_from_slice(&["-o", out]);
        args.extend_from_slice(link);
        args.extend_from_slice(extra);
        driver(cache, &args)
    };
    link_to("out", cache, &["-Wl,--incremental,--no-fork"]);
    std::fs::write(dir.join(edit.0), edit.1).unwrap();
    let mut args = compile.to_vec();
    args.extend_from_slice(&["-c", edit.0]);
    driver("0", &args);
    let stats = link_to("out", cache, &["-Wl,--incremental,--no-fork,--stats"]);
    link_to("fresh", "0", &[]);
    stats
}

#[cfg(target_os = "linux")]
pub(crate) fn scratch(names: &[&str]) -> tempfile::TempDir {
    let temp = tempfile::tempdir().unwrap();
    for name in names {
        bald_test_support_base::fs::make_file_link(bald_test_support_base::bald_executable(), temp.path().join(name))
            .unwrap();
    }
    temp
}

pub(crate) fn gcc(dir: &Path, cache: &str, args: &[&str]) -> String {
    command_stderr(
        Command::new("gcc").current_dir(dir).env("BALD_CACHE", cache).arg(format!("-B{}", dir.display())).args(args),
    )
}

pub(crate) fn gnu_dir() -> tempfile::TempDir {
    let temp = tempfile::tempdir().unwrap();
    bald_as(temp.path(), "ld");
    temp
}

/// The Mach-O header's `flags` word.
pub(crate) fn header_flags(image: &Path) -> u32 {
    let data = std::fs::read(image).unwrap();
    u32::from_le_bytes(data[24..28].try_into().unwrap())
}

pub(crate) fn history(dir: &Path) -> History {
    let bytes = std::fs::read(dir.join("cache.relink-policy")).unwrap();
    let word = |i: usize| u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap());
    History::decode(&bytes, word(1), word(2)).unwrap()
}

/// Whether the image's load command for `libp.dylib` is `LC_LOAD_WEAK_DYLIB`.
pub(crate) fn libp_weak(image: &Path) -> bool {
    let data = std::fs::read(image).unwrap();
    let u32_at = |at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
    let mut at = 32;
    for _ in 0..u32_at(16) {
        let (cmd, size) = (u32_at(at), u32_at(at + 4) as usize);
        if cmd == 0xc || cmd == 0x8000_0018 {
            let name = &data[at + u32_at(at + 8) as usize..at + size];
            if name.split(|&b| b == 0).next().unwrap().ends_with(b"libp.dylib") {
                return cmd != 0xc;
            }
        }
        at += size;
    }
    panic!("no load command for libp.dylib in {}", image.display());
}

/// A stand-in SDK: libSystem exporting `system`, and the `libp.dylib` stub
/// `libp`.
#[cfg(target_os = "linux")]
pub(crate) fn macho_sdk(t: &Md, system: &str, libp: Tbd) -> PathBuf {
    stub_sdk(t.path("sdk"), &[("libSystem.tbd", Tbd::new("/usr/lib/libSystem.B.dylib", system)), ("libp.tbd", libp)])
}

#[cfg(target_os = "linux")]
pub(crate) struct MachoEdit {
    pub(crate) cached: PathBuf,
    pub(crate) fresh: PathBuf,
    pub(crate) reference: Option<PathBuf>,
    pub(crate) stats: String,
}

/// Compile `fixed` and `first` for `arch`, link them `--incremental` with a
/// private cache, then recompile `second` in place of `first` and relink with
/// the same cache.
#[cfg(target_os = "linux")]
pub(crate) fn macho_edit(
    system: &str,
    arch: &str,
    version: &str,
    (fixed, fixed_flags): (&str, &[&str]),
    first: &str,
    second: &str,
    flags: &[&str],
) -> Option<(Md, MachoEdit)> {
    if !have_tools() {
        eprintln!("skipping: clang/llvm tools for Mach-O are missing");
        return None;
    }
    let t = Md::new();
    let root = macho_sdk(&t, system, Tbd::new("/usr/lib/libp.dylib", "_p1").weak("_pw"));
    let triple = format!("{arch}-apple-macos11");
    let target = ["clang", "-target", triple.as_str()];
    let fixed = t.compile(&target, "fixed.c", fixed, &[&["-O1"], fixed_flags].concat());
    let link = |linker: &Path, out: &Path, cache: Option<&Path>, edited: &Path| {
        let mut command = Command::new(linker);
        match cache {
            Some(cache) => command.args(["--incremental", "--no-fork", "--stats"]).env("BALD_CACHE", cache),
            None => command.env("BALD_CACHE", "0"),
        };
        let output = command
            .args(["-arch", arch, "-platform_version", "macos", version, version, "-syslibroot"])
            .arg(&root)
            .args(["-lSystem", "-lp"])
            .args(flags)
            .arg("-o")
            .arg(out)
            .arg(edited)
            .arg(&fixed)
            .output()
            .unwrap();
        assert_success(&output, "link");
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    let bald = bald_test_support_base::bald_executable();
    let cache = t.path("cache");
    std::fs::create_dir_all(t.path("cached")).unwrap();
    let cached = t.path("cached/out");
    let edited = t.compile(&target, "edited.c", first, &["-O1"]);
    link(&bald, &cached, Some(&cache), &edited);
    std::thread::sleep(std::time::Duration::from_millis(1100));
    let edited = t.compile(&target, "edited.c", second, &["-O1"]);
    let stats = link(&bald, &cached, Some(&cache), &edited);
    let fresh = t.path("fresh");
    link(&bald, &fresh, None, &edited);
    let reference = reference_lld_path(Flavor::Ld64Lld);
    let reference = reference.is_file().then(|| {
        let out = t.path("reference");
        link(&reference, &out, None, &edited);
        out
    });
    let stats = stats
        .lines()
        .filter(|line| line.contains("patch-place") || line.contains("declined") || line.contains("replan"))
        .collect::<Vec<_>>()
        .join("\n");
    Some((t, MachoEdit { cached, fresh, reference, stats }))
}

pub(crate) fn readelf(image: &Path, flag: &str) -> String {
    let output = Command::new("readelf").args(["-W", flag]).arg(image).output().unwrap();
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// Runs `program`; returns its stdout.
pub(crate) fn stdout_of(program: &Path) -> String {
    let output = Command::new(program).output().unwrap();
    assert!(output.status.success(), "{}: {}", program.display(), String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).into_owned()
}

pub(crate) fn success(output: Output) -> String {
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stderr).unwrap()
}

#[cfg(target_os = "linux")]
pub(crate) fn compile_pe(dir: &Path, source: &str, object: &str) {
    let compiler = if source.ends_with(".cpp") { "clang++" } else { "clang" };
    command_stderr(command_in(compiler, dir).args([
        "--target=x86_64-pc-windows-msvc",
        "-O1",
        "-c",
        source,
        "-o",
        object,
    ]));
}

/// Install v1.o, then replace it with v2.o and check the patched program
/// against a cold link and (when available) the reference linker.
#[cfg(target_os = "linux")]
pub(crate) fn check_pe_patch(dir: &Path, objects: &[&str], before: i32, after: i32, edit: &str, failure: &str) {
    let lld_link = dir.join("lld-link");
    std::os::unix::fs::symlink(bald_test_support_base::bald_executable(), &lld_link).unwrap();
    let args = ["/nologo", "/machine:x64", "/entry:mainCRTStartup", "/subsystem:console"];
    let link = |out: &str, cache: &str| {
        command_stderr(
            command_in(&lld_link, dir)
                .args(args)
                .args(["/incremental", "/timestamp:0", "--no-fork", "--stats"])
                .args(objects)
                .arg(format!("/out:{out}"))
                .env("BALD_CACHE", cache),
        )
    };
    std::fs::copy(dir.join("v1.o"), dir.join("u1.o")).unwrap();
    link("out.exe", "cache");
    assert_eq!(wine_exit(dir, "out.exe"), Some(before));
    std::thread::sleep(std::time::Duration::from_millis(1100));
    std::fs::copy(dir.join("v2.o"), dir.join("u1.o")).unwrap();
    let log = link("out.exe", "cache");
    assert!(log.contains("patch-link"), "{edit} should retain incremental patching: {log}");
    link("scratch/out.exe", "0");
    assert_eq!(wine_exit(dir, "scratch/out.exe"), Some(after), "fresh link");
    let reference = reference_lld_path(Flavor::LldLink);
    if reference.exists() {
        command_stderr(command_in(reference, dir).args(args).args(objects).arg("/out:ref.exe"));
        assert_eq!(wine_exit(dir, "ref.exe"), Some(after), "reference lld-link");
    }
    assert_eq!(wine_exit(dir, "out.exe"), Some(after), "{failure}: {log}");
}

/// Runs `exe` under wine and returns its exit code.
#[cfg(target_os = "linux")]
fn wine_exit(dir: &Path, exe: &str) -> Option<i32> {
    // Wine 9.0 aborts at start-up when TMPDIR is set.
    let mut wine = Command::new("wine");
    wine.current_dir(dir).arg(exe).env("WINEDEBUG", "-all").env_remove("TMPDIR");
    wine.output().unwrap().status.code()
}

pub(crate) fn write(dir: &Path, name: &str, text: &str) {
    std::fs::write(dir.join(name), text).unwrap();
}

/// Build a batch in which only the first input defines `value`. Each
/// variant has a separate first object so that staging only copies files.
#[cfg(target_os = "linux")]
pub(crate) fn batch_inputs(dir: &Path, variants: &[(&str, &str, usize, u8)]) -> Vec<String> {
    for (name, reference, bytes, value) in variants {
        for first in [false, true] {
            let symbol = if first { ".globl value\nvalue:\n" } else { "" };
            bald_test_support_incremental::x86_64_asm(
                dir,
                &format!("{name}-{first}"),
                &format!(
                    ".data\n.quad {reference}\n.fill 32,1,0\n{symbol}.fill {bytes},1,{value}\n.section .note.GNU-stack,\"\",@progbits\n"
                ),
            );
        }
    }
    (0..64).map(|i| format!("input-{i}.o")).collect()
}

#[cfg(target_os = "linux")]
pub(crate) fn stage_batch(dir: &Path, inputs: &[String], variant: &str) {
    for (index, name) in inputs.iter().enumerate() {
        std::fs::copy(dir.join(format!("{variant}-{}.o", index == 0)), dir.join(name)).unwrap();
    }
}

#[cfg(target_os = "linux")]
pub(crate) fn check_batch(dir: &Path, link: &impl Fn(bool) -> String, exit: i32) {
    let output = bald_test_support_incremental::linked_output(dir);
    assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(exit));
    link(true);
    assert_eq!(output, std::fs::read(dir.join("fresh")).unwrap());
}
