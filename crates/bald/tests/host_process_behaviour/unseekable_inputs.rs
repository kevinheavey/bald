//! Inputs that cannot be read twice or seeked: named FIFOs and pipes
//! (`/dev/stdin`, `<(...)`), which every reference linker reads as a stream.
//! These are regression tests for open bugs found in a fourth CLI audit:
//! each fails until its bug is fixed.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_drivers::write_fixture;
use bald_test_support_drivers::{CheckedCommand, command_in};
use bald_test_support_host_tools::skip_unless;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

/// Assemble `source` for `triple` into `dir/name`.
fn assemble(dir: &Path, triple: &str, name: &str, source: &str) -> PathBuf {
    let src = write_fixture(dir.join(format!("{name}.s")), source);
    let obj = dir.join(name);
    Command::new("llvm-mc")
        .args(["-filetype=obj", &format!("-triple={triple}")])
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .checked_output();
    obj
}

fn have_llvm_mc() -> bool {
    let found = Command::new("llvm-mc").arg("--version").output().is_ok();
    if !found {
        eprintln!("skipping: llvm-mc not installed");
    }
    found
}

/// Run `command` with `stdin` written to a pipe on its standard input,
/// killing it after 60 seconds; `None` when it did not finish.
fn run_with_stdin(command: &mut Command, stdin: &[u8]) -> Option<Output> {
    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let mut pipe = child.stdin.take().unwrap();
    let bytes = stdin.to_vec();
    std::thread::spawn(move || {
        // The linker may stop reading early; a broken pipe is its answer.
        let _ = pipe.write_all(&bytes);
    });
    let deadline = Instant::now() + Duration::from_secs(60);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() > deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            return None;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    Some(child.wait_with_output().unwrap())
}

fn assert_linked(what: &str, out: Option<Output>) {
    let out = out.unwrap_or_else(|| panic!("{what}: still running after 60 seconds"));
    assert!(out.status.success(), "{what}: {}", String::from_utf8_lossy(&out.stderr));
}

/// Deciding whether to use the incremental layout by default, Bald read the
/// first bytes of every input to look for debug info. From a named FIFO that
/// read took the data, and opening the FIFO again for the link then waited
/// for a writer forever; from a pipe the link found it empty. lld opens such
/// an input once. (The test environment turns the default off; this test
/// removes that.)
#[test]
fn fifo_and_pipe_objects_are_read_once() {
    skip_unless!(have_llvm_mc());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "x86_64-linux-gnu", "start.o", ".globl _start\n_start: call f\nret\n");
    let f = assemble(dir, "x86_64-linux-gnu", "f.o", ".globl f\nf: ret\n");
    let bytes = std::fs::read(&f).unwrap();
    let linker = bald_as(dir, "ld.lld");

    let out = run_with_stdin(
        command_in(&linker, dir).env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL").args([
            "start.o",
            "/dev/stdin",
            "-o",
            "pipe",
        ]),
        &bytes,
    );
    assert_linked("ld.lld with a pipe on /dev/stdin", out);

    let fifo = dir.join("f.fifo");
    let made = Command::new("mkfifo").arg(&fifo).status().unwrap();
    assert!(made.success(), "mkfifo");
    let writer = fifo.clone();
    std::thread::spawn(move || {
        // Blocks until the linker opens the FIFO; a second open would wait
        // for a writer that has gone.
        if let Ok(mut file) = std::fs::OpenOptions::new().write(true).open(&writer) {
            let _ = file.write_all(&bytes);
        }
    });
    let out = run_with_stdin(
        command_in(&linker, dir)
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .args(["start.o", "f.fifo", "-o", "fifo"]),
        &[],
    );
    assert_linked("ld.lld with a named FIFO", out);
}

/// lld-link, wasm-ld and ld64.lld read a pipe input as a stream; Bald did so
/// only for ELF and failed elsewhere with "cannot read /dev/stdin: Illegal
/// seek". (`BALD_INCREMENTAL=0` keeps the incremental probe above out of it.)
#[test]
fn pipe_inputs_link_in_every_driver() {
    skip_unless!(have_llvm_mc());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    let coff = assemble(dir, "x86_64-pc-windows-msvc", "c.obj", ".globl main\nmain: ret\n");
    let wasm = assemble(dir, "wasm32", "w.o", ".globl f\n.type f,@function\nf:\n.functype f () -> ()\nend_function\n");
    let macho = assemble(dir, "arm64-apple-macos11", "m.o", ".globl _f\n_f: ret\n");
    for (driver, object, args) in [
        ("lld-link", &coff, &["/dev/stdin", "/entry:main", "/subsystem:console", "/out:x.exe"][..]),
        ("wasm-ld", &wasm, &["--no-entry", "/dev/stdin", "-o", "x.wasm"]),
        (
            "ld64.lld",
            &macho,
            &["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib", "/dev/stdin", "-o", "x"],
        ),
    ] {
        let bytes = std::fs::read(object).unwrap();
        let mut command = Command::new(bald_as(dir, driver));
        command.current_dir(dir).env("BALD_INCREMENTAL", "0").args(args);
        assert_linked(driver, run_with_stdin(&mut command, &bytes));
    }
}

/// An implicit linker script (a positional input that is not an object)
/// read from a pipe: lld links it. Bald's script-cycle guard canonicalized
/// `/dev/stdin` to `pipe:[N]`, which does not exist ("opening script
/// /dev/stdin: No such file or directory").
#[test]
fn implicit_script_from_a_pipe() {
    skip_unless!(have_llvm_mc());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "x86_64-linux-gnu", "start.o", ".globl _start\n_start: ret\n");
    let mut command = Command::new(bald_as(dir, "ld.lld"));
    command.current_dir(dir).env("BALD_INCREMENTAL", "0").args(["start.o", "/dev/stdin", "-o", "out"]);
    assert_linked("ld.lld with a script on /dev/stdin", run_with_stdin(&mut command, b"foo = 0x1234;\n"));
}

/// lld prints `-y`/`--trace-symbol` lines with `message()`, on standard
/// output (Bald's wasm-ld already does); Bald's ld.lld wrote them to
/// standard error. GNU ld writes them to standard error, as Bald does.
#[test]
fn lld_trace_symbol_goes_to_standard_output() {
    skip_unless!(have_llvm_mc());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "x86_64-linux-gnu", "start.o", ".globl _start\n_start: ret\n");
    let out = command_in(bald_as(dir, "ld.lld"), dir).args(["-y", "_start", "start.o", "-o", "out"]).checked_output();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("definition of _start"),
        "stdout: {stdout:?}, stderr: {:?}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// The relink cache notes the files that options name. The link then opened
/// them again, and waited for ever for the writer of a named FIFO.
#[test]
fn fifos_named_by_options_are_read_once() {
    skip_unless!(have_llvm_mc());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "x86_64-pc-windows-msvc", "c.obj", ".globl main\nmain: ret\n");
    let wasm = ".functype gone () -> ()\n.globl _start\n.type _start,@function\n_start:\n.functype _start () -> ()\n";
    assemble(dir, "wasm32", "w.o", &format!("{wasm}call gone\nend_function\n"));
    let fifo = dir.join("fifo");
    assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success(), "mkfifo");
    let manifest = "<assembly xmlns=\"urn:schemas-microsoft-com:asm.v1\" manifestVersion=\"1.0\"/>";
    let pe = ["c.obj", "/entry:main", "/subsystem:console", "/debug", "/out:x.exe"];
    for (driver, option, text, args) in [
        ("lld-link", "/pdbstream:x=fifo", "stream", &pe[..]),
        ("lld-link", "/natvis:fifo", "<AutoVisualizer/>", &pe),
        ("lld-link", "/manifestinput:fifo", manifest, &[&pe[..], &["/manifest:embed"]].concat()),
        ("lld-link", "@fifo", "/opt:ref", &pe),
        ("wasm-ld", "--allow-undefined-file=fifo", "gone\n", &["w.o", "-o", "x.wasm"]),
    ] {
        // The later links of an output record more.
        for link in 0..5 {
            let writer = fifo.clone();
            std::thread::spawn(move || {
                if let Ok(mut file) = std::fs::OpenOptions::new().write(true).open(&writer) {
                    let _ = file.write_all(text.as_bytes());
                }
            });
            let mut command = command_in(bald_as(dir, driver), dir);
            command.env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL").arg(option).args(args);
            assert_linked(&format!("{driver} {option}, link {link}"), run_with_stdin(&mut command, &[]));
        }
        if option.starts_with("/pdbstream") {
            assert!(std::fs::read(dir.join("x.pdb")).unwrap().windows(6).any(|bytes| bytes == b"stream"));
        }
    }
}

/// `--reproduce` read each input again for its tar, and the search for a
/// library or a target's machine opened candidates before the link did.
#[test]
fn searches_and_reproductions_leave_fifos_to_the_link() {
    skip_unless!(have_llvm_mc());
    let temporary = tempfile::tempdir().unwrap();
    let dir = temporary.path();
    assemble(dir, "x86_64-linux-gnu", "start.o", ".globl _start\n_start: call f\nret\n");
    assemble(dir, "x86_64-linux-gnu", "f.o", ".globl f\nf: ret\n");
    assemble(dir, "x86_64-pc-windows-gnu", "start.obj", ".globl start\nstart: call f\nret\n");
    assemble(dir, "x86_64-pc-windows-gnu", "f.obj", ".globl f\nf: ret\n");
    let fifo = dir.join("libf.a");
    assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success(), "mkfifo");
    let elf = ["-m", "elf_x86_64", "start.o", "-L.", "-o", "out"];
    let pe = ["-m", "i386pep", "-e", "start", "start.obj", "-L.", "-o", "out.exe"];
    for (driver, object, args) in [
        ("ld.lld", "f.o", [&elf[..], &["libf.a", "--reproduce=r.tar"]].concat()),
        ("ld.lld", "f.o", [&elf[..], &["-lf"]].concat()),
        ("ld.bfd", "f.o", [&elf[..], &["-lf"]].concat()),
        ("ld.bfd", "f.o", [&["libf.a"], &elf[..]].concat()),
        ("ld.bfd", "f.obj", [&pe[..], &["-lf"]].concat()),
        ("ld.lld", "f.obj", [&pe[..], &["libf.a", "--reproduce=r.tar"]].concat()),
    ] {
        let bytes = std::fs::read(dir.join(object)).unwrap();
        let writer = fifo.clone();
        std::thread::spawn(move || {
            if let Ok(mut file) = std::fs::OpenOptions::new().write(true).open(&writer) {
                let _ = file.write_all(&bytes);
            }
        });
        let out = run_with_stdin(command_in(bald_as(dir, driver), dir).args(&args), &[]);
        assert_linked(&format!("{driver} {args:?}"), out);
        if args.contains(&"--reproduce=r.tar") {
            let tar = std::fs::read(dir.join("r.tar")).unwrap();
            let object = std::fs::read(dir.join(object)).unwrap();
            assert!(tar.windows(object.len()).any(|part| part == object), "{driver} {args:?}: the object is stored");
        }
    }
}
